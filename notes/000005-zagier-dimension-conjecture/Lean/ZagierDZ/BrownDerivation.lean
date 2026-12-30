import ZagierDZ.MatrixA
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Section 3: Formalization of Brown's Derivation Operator `D_r` on Double Zeta Values

In Brown (`arXiv:1102.1310`, eqs. (2.5)–(2.6), Theorem 3.5, Definition 3.6, Definition 4.4,
eqs. (4.9)–(4.11)), with the standard series convention
  `ζ(r, s) := ∑_{n_1 > n_2 ≥ 1} 1 / (n_1^r * n_2^s)`,
the iterated integral word `ρ(a, b) = (1, 0^{a - 1}, 1, 0^{b - 1})` (`a ≥ 1, b ≥ 2`) satisfies
  `I^m(0; 1, 0^{a - 1}, 1, 0^{b - 1}; 1) = (-1)^2 ∑_{0 < k_1 < k_2} 1 / (k_1^a * k_2^b) = +ζ^m(b, a)`.
For an odd integer `r` with `3 ≤ r ≤ a + b - 3`, Brown's derivation `D_r` sums over all cuts
`p ∈ {0, 1, ..., a + b - r}` of
  `I^L(x_p; x_{p+1}, ..., x_{p+r}; x_{p+r+1}) ⊗ I^m(0; x_1, ..., x_p, x_{p+r+1}, ..., x_N; 1)`.
Since every nonzero cut produces the single zeta word `I^m(0; 1, 0^{a + b - r - 1}; 1) = -ζ^m(a + b - r)`
while the normalized left-factor evaluation `leftFactorVal a b r p` equals literally
`c_r^φ(I^L(a_p; a_{p+1}, ..., a_{p+r}; a_{p+r+1}))` (derived in `J_formula_of_recurrence` from
`J_0 = -1` and the exact `(0)`-shuffle recurrence `u J_u + (r - u) J_{u - 1} = 0`, `1 ≤ u ≤ r - 1`),
negating `leftFactorVal` by the `-1` sign from the right factor yields the exact net coefficient on
`ζ^m(a + b - r)`.

We formalize this cut sum directly and prove unconditionally in Lean 4:
1. `lemma_3_1_brownDR_formula` (Lemma 3.4): for all `a ≥ 3, b ≥ 3` and odd `r` with `3 ≤ r ≤ a + b - 3`,
   `brownDR a b r = 1_{b ≤ r} · (-1)^{b - 1} C(r - 1, b - 1) - 1_{a ≤ r} · (-1)^{a - 1} C(r - 1, a - 1) + δ_{a, r}`.
2. `brownCoactionDR_eq_matA` (Theorem 3.5): for `a = oddIdx m i ∈ O_m` and `b = 2m - a`, representing
   `ζ^m(b, a) = ζ^m(2m - a, a)`, the exact coaction coefficient on `ζ^m(2m - r)` is
   `A^{(m)}_{a, r} = C(r - 1, 2m - a - 1) - C(r - 1, a - 1) + δ_{a, r}`.
3. `brownCoactionDR_even` (Proposition 3.6), `brownCoactionDR_all_eq_matM` (Theorem 3.7), and
   `ker_brownFullDeconc_eq_span_f2m` (Proposition 3.8).
-/

namespace ZagierDZ

/-- The `k`-th interior letter `x_k` (`1 ≤ k ≤ a + b`) of Brown's binary word
`1, 0^{a - 1}, 1, 0^{b - 1}` representing `ζ^m(b, a) = ∑_{n_1 > n_2 ≥ 1} 1 / (n_1^b n_2^a)`
(Brown `arXiv:1102.1310`, eqs. (2.5)–(2.6)). Here `true` denotes `1` and `false` denotes `0`. -/
def zetaLetter (a b k : ℕ) : Bool :=
  decide (k = 1 ∨ k = a + 1 ∨ k = a + b + 1)

lemma zetaLetter_between {a b k : ℕ} (h2 : 2 ≤ k) (ha : k ≤ a) : zetaLetter a b k = false := by
  simp [zetaLetter]; omega

lemma zetaLetter_at_ap1 {a b : ℕ} : zetaLetter a b (a + 1) = true := by
  simp [zetaLetter]

lemma zetaLetter_after {a b k : ℕ} (ha : a + 2 ≤ k) (hN : k ≤ a + b) : zetaLetter a b k = false := by
  simp [zetaLetter]; omega

lemma zetaLetter_lt_one {a b : ℕ} : zetaLetter a b 0 = false := by
  simp [zetaLetter]

lemma zetaLetter_at_one {a b : ℕ} : zetaLetter a b 1 = true := by
  simp [zetaLetter]

/-- Quotient admissibility for the cut at `p ∈ {0, ..., N - r}`:
`I^m(0; a_1, ..., a_p, a_{p+r+1}, ..., a_N; 1)` starts with `a_1 = 1` if `p ≥ 1`,
and starts with `a_{r+1}` if `p = 0`. Thus it is admissible iff `p ≥ 1` or `a_{r+1} = 1`. -/
def quotAdmissible (a b r p : ℕ) : Prop :=
  1 ≤ p ∨ zetaLetter a b (r + 1) = true

instance (a b r p : ℕ) : Decidable (quotAdmissible a b r p) :=
  inferInstanceAs (Decidable (1 ≤ p ∨ zetaLetter a b (r + 1) = true))

/-- Left-factor value `c_r^φ(I^L(a_p; a_{p+1}, ..., a_{p+r}; a_{p+r+1}))` under Brown's normalized
coefficient `c_r^φ`, for the cuts of the depth-two word `ρ(a, b) = (1, 0^{a - 1}, 1, 0^{b - 1})` of
`ζ^m(b, a)` (paper Definition 3.2(ii)):
- vanishes if `a_p = a_{p+r+1}` (closed loop) or if `[a_{p+1}, ..., a_{p+r}]` contains no `1`
  (for this word a slice with two `1`s occurs only at `p = 0` with `r > a`, a closed loop);
- if `a_p = 1, a_{p+r+1} = 0`, applies path reversal `I2` (factor `(-1)^r`, reversing the list);
- evaluates `I^L(0; 0^u, 1, 0^v; 1)` (`u + v = r - 1`, `0 ≤ u ≤ r - 1`) to `-(-1)^u C(r - 1, u)`,
  derived in `J_formula_of_recurrence` from `J_0 = -1` and the `(0)`-shuffle recurrence
  `u J_u + (r - u) J_{u - 1} = 0` (`1 ≤ u ≤ r - 1`). -/
def leftFactorVal (a b r p : ℕ) : ℤ :=
  let x0 := zetaLetter a b p
  let x1 := zetaLetter a b (p + r + 1)
  if x0 = x1 then 0
  else
    let mid : List Bool := (List.range r).map (fun t => zetaLetter a b (p + 1 + t))
    let mid' : List Bool := if x0 then mid.reverse else mid
    let u := mid'.findIdx id
    if u < r ∧ mid'.count true = 1 then
      let signI2 : ℤ := if x0 then (-1 : ℤ) ^ r else 1
      0 - signI2 * ((-1 : ℤ) ^ u * (Nat.choose (r - 1) u : ℤ))
    else 0

/-- The `p`-th cut term in Brown's Definition 4.4 for
`D_r(I^m(0; 1, 0^{a - 1}, 1, 0^{b - 1}; 1)) = D_r ζ^m(b, a)`: whenever `quotAdmissible` holds,
the right factor `I^m(0; 1, 0^{a + b - r - 1}; 1) = -ζ^m(a + b - r)` contributes a single `-1`
sign multiplying `leftFactorVal a b r p = c_r^φ(I^L)`. -/
def brownCutTerm (a b r p : ℕ) : ℤ :=
  if quotAdmissible a b r p then -leftFactorVal a b r p else 0

/-- Total Connes–Kreimer / Brown cut sum for
`D_r(I^m(0; 1, 0^{a - 1}, 1, 0^{b - 1}; 1)) = D_r ζ^m(b, a)` evaluated via
the normalized coefficient `c_r^φ ⊗ id` (incorporating the `-1` sign from `I^m(0; 1, 0^{w-1}; 1) = -ζ^m(w)`). -/
def brownDR (a b r : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (a + b - r + 1), brownCutTerm a b r p

/-! ### Helper lemmas for `mid` generated by maps over `Finset.range` -/

lemma map_range_all_false {f : ℕ → Bool} {r : ℕ} (h : ∀ t < r, f t = false) :
    (List.range r).map f = List.replicate r false := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact h i (by simp at hi1; exact hi1)

lemma replicate_false_reverse (r : ℕ) : (List.replicate r false).reverse = List.replicate r false := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp [List.getElem_replicate]

lemma findIdx_replicate_false_eq_length (r : ℕ) :
    (List.replicate r false).findIdx id = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.findIdx_cons]
    have h1 : id false = false := rfl
    have h2 : (id false = true) = False := by decide
    simp only [h2, ↓reduceIte]
    exact congrArg (· + 1) ih

lemma findIdx_replicate_false_true_replicate_false (u v : ℕ) :
    (List.replicate u false ++ true :: List.replicate v false).findIdx id = u := by
  induction u with
  | zero =>
    rw [List.replicate_zero, List.nil_append, List.findIdx_cons]
    simp
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append, List.findIdx_cons]
    have h1 : id false = false := rfl
    have h2 : (id false = true) = False := by decide
    simp only [h2, ↓reduceIte]
    exact congrArg (· + 1) ih

lemma count_true_replicate_false_eq_zero (n : ℕ) :
    (List.replicate n false).count true = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

lemma count_true_replicate_false_true_replicate_false (u v : ℕ) :
    (List.replicate u false ++ true :: List.replicate v false).count true = 1 := by
  rw [List.count_append, List.count_cons, count_true_replicate_false_eq_zero,
    count_true_replicate_false_eq_zero]
  simp

/-- Evaluating `leftFactorVal` when all middle letters are `false`: vanishes identically. -/
lemma getElem_true_cons_replicate {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    (true :: List.replicate n false)[k]'(by simp; omega) = false := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [List.getElem_replicate]

lemma leftFactorVal_eq_zero_of_all_false {a b r p : ℕ}
    (h : ∀ t < r, zetaLetter a b (p + 1 + t) = false) :
    leftFactorVal a b r p = 0 := by
  unfold leftFactorVal
  dsimp only
  rw [map_range_all_false h, replicate_false_reverse]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · simp [findIdx_replicate_false_eq_length]

/-- Evaluating `leftFactorVal = c_r^φ(I^L)` when `x0 = false, x1 = true` with `mid' = 0^u 1 0^v`
(`0 ≤ u ≤ r - 1`): equals `-(-1)^u C(r - 1, u)`. -/
lemma leftFactorVal_zero_to_one {a b r p u v : ℕ} (hu : u < r)
    (hx0 : zetaLetter a b p = false) (hx1 : zetaLetter a b (p + r + 1) = true)
    (hmid : (List.range r).map (fun t => zetaLetter a b (p + 1 + t)) =
      List.replicate u false ++ true :: List.replicate v false) :
    leftFactorVal a b r p = -((-1 : ℤ) ^ u * (Nat.choose (r - 1) u : ℤ)) := by
  unfold leftFactorVal
  dsimp only
  have hne : ¬ (zetaLetter a b p = zetaLetter a b (p + r + 1)) := by rw [hx0, hx1]; decide
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hmid, hx0,
    ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true),
    findIdx_replicate_false_true_replicate_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcnt : (List.replicate u false ++ true :: List.replicate v false).count true = 1 :=
    count_true_replicate_false_true_replicate_false u v
  simp only [hu, hcnt, and_self, ↓reduceIte]
  ring

/-- Case `p = 0`: for `3 ≤ a, 3 ≤ b, 3 ≤ r ≤ a + b - 3`,
`c_r^φ(I^L) = leftFactorVal a b r 0 = -1` if `a = r` (else `0`), so
`brownCutTerm a b r 0 = -leftFactorVal a b r 0 = if a = r then 1 else 0`. -/
lemma brownCutTerm_zero {a b r : ℕ} (ha : 3 ≤ a) (hr_lo : 3 ≤ r) (hr_hi : r ≤ a + b - 3) :
    brownCutTerm a b r 0 = if a = r then 1 else 0 := by
  simp only [brownCutTerm]
  by_cases har : a = r
  · subst har
    have hq : quotAdmissible a b a 0 := Or.inr zetaLetter_at_ap1
    rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
    have hx1 : zetaLetter a b (0 + a + 1) = true := by rw [zero_add, zetaLetter_at_ap1]
    have hmid : (List.range a).map (fun t => zetaLetter a b (0 + 1 + t)) =
        List.replicate 0 false ++ true :: List.replicate (a - 1) false := by
      rw [List.replicate_zero, List.nil_append]
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 _
        simp only [List.getElem_map, List.getElem_range, List.getElem_cons, List.getElem_replicate]
        have hidx_lt : idx < a := by simp only [List.length_map, List.length_range] at h1; exact h1
        split_ifs with h0
        · have : 0 + 1 + idx = 1 := by omega
          rw [this, zetaLetter_at_one]
        · exact zetaLetter_between (by omega) (by omega)
    rw [leftFactorVal_zero_to_one (by omega) zetaLetter_lt_one hx1 hmid, pow_zero, one_mul,
      Nat.choose_zero_right]
    simp only [↓reduceIte]
    ring
  · have hnq : ¬ quotAdmissible a b r 0 := by
      rintro (h | h)
      · omega
      · by_cases hlt : r < a
        · rw [zetaLetter_between (by omega) (by omega)] at h; exact Bool.false_ne_true h
        · rw [zetaLetter_after (by omega) (by omega)] at h; exact Bool.false_ne_true h
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnq), ite_eq_right_iff.mpr (fun h => absurd h har)]

/-- Helper: for `1 ≤ x ≤ r`, `(-1)^r * (-1)^(r - x) = -(-1)^(x - 1)`. -/
lemma neg_one_pow_odd_sub {r x : ℕ} (_hrodd : Odd r) (_hx1 : 1 ≤ x) (hxr : x ≤ r) :
    (-1 : ℤ) ^ r * (-1 : ℤ) ^ (r - x) = -((-1 : ℤ) ^ (x - 1)) := by
  have hexp : r + (r - x) = (x - 1) + 2 * (r - x) + 1 := by omega
  calc (-1 : ℤ) ^ r * (-1 : ℤ) ^ (r - x)
      = (-1 : ℤ) ^ (r + (r - x)) := (pow_add (-1 : ℤ) r (r - x)).symm
    _ = (-1 : ℤ) ^ ((x - 1) + 2 * (r - x) + 1) := by rw [hexp]
    _ = ((-1 : ℤ) ^ (x - 1) * ((-1 : ℤ) ^ 2) ^ (r - x)) * (-1 : ℤ) := by
          rw [pow_add, pow_add, pow_mul, pow_one]
    _ = -((-1 : ℤ) ^ (x - 1)) := by norm_num

/-- Case `p = 1`: for `3 ≤ a, 3 ≤ b`, odd `r` with `3 ≤ r ≤ a + b - 3`,
`brownCutTerm a b r 1 = if a ≤ r then -(-1)^{a - 1} C(r - 1, a - 1) else 0`. -/
lemma brownCutTerm_one {a b r : ℕ} (ha : 2 ≤ a) (_hb : 2 ≤ b)
    (hr_lo : 3 ≤ r) (hrodd : Odd r) (hr_hi : r ≤ a + b - 3) :
    brownCutTerm a b r 1 =
      if a ≤ r then -((-1 : ℤ) ^ (a - 1) * (Nat.choose (r - 1) (a - 1) : ℤ)) else 0 := by
  simp only [brownCutTerm]
  have hq : quotAdmissible a b r 1 := Or.inl le_rfl
  rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
  by_cases har : a ≤ r
  · rw [ite_eq_left_iff.mpr (fun h => absurd har h)]
    have hx0 : zetaLetter a b 1 = true := zetaLetter_at_one
    have hx1 : zetaLetter a b (1 + r + 1) = false := by
      by_cases hre : r = a
      · subst hre; exact zetaLetter_after (by omega) (by omega)
      · exact zetaLetter_after (by omega) (by omega)
    have hmid : (List.range r).map (fun t => zetaLetter a b (1 + 1 + t)) =
        List.replicate (a - 1) false ++ true :: List.replicate (r - a) false := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 _
        simp only [List.getElem_map, List.getElem_range]
        have hidx_lt : idx < r := by simp only [List.length_map, List.length_range] at h1; exact h1
        by_cases hlt : idx < a - 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
            zetaLetter_between (by omega) (by omega)]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          by_cases heq : idx = a - 1
          · subst heq
            simp only [Nat.sub_self, List.getElem_cons_zero]
            have : 1 + 1 + (a - 1) = a + 1 := by omega
            rw [this, zetaLetter_at_ap1]
          · have hget : (true :: List.replicate (r - a) false)[idx - (a - 1)]'
                (by simp; omega) = false :=
              getElem_true_cons_replicate (by omega) (by omega)
            rw [hget]
            exact zetaLetter_after (by omega) (by omega)
    have hrev : (List.replicate (a - 1) false ++ true :: List.replicate (r - a) false).reverse =
        List.replicate (r - a) false ++ true :: List.replicate (a - 1) false := by
      rw [List.reverse_append, List.reverse_cons, List.reverse_replicate,
        List.reverse_replicate, List.append_assoc]
      simp
    unfold leftFactorVal
    dsimp only
    have hfeq : ¬ (zetaLetter a b 1 = zetaLetter a b (1 + r + 1)) := by rw [hx0, hx1]; decide
    rw [ite_eq_right_iff.mpr (fun h => absurd h hfeq), hmid, hx0,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), hrev, findIdx_replicate_false_true_replicate_false]
    have hcnt := count_true_replicate_false_true_replicate_false (r - a) (a - 1)
    have hlen : r - a < r := by omega
    simp only [hlen, hcnt, and_self, ↓reduceIte]
    have hsign := neg_one_pow_odd_sub hrodd (by omega : 1 ≤ a) har
    have hch : Nat.choose (r - 1) (r - a) = Nat.choose (r - 1) (a - 1) := by
      rw [← Nat.choose_symm (by omega : r - a ≤ r - 1)]
      congr 1; omega
    rw [← mul_assoc, hsign, hch]
    ring
  · rw [ite_eq_right_iff.mpr (fun h => absurd h har)]
    have h0 := leftFactorVal_eq_zero_of_all_false (a := a) (b := b) (r := r) (p := 1)
      (fun t ht => zetaLetter_between (by omega) (by omega))
    simpa [leftFactorVal] using h0

/-- Case `p = N - r`: for `3 ≤ a, 3 ≤ b`, odd `r` with `3 ≤ r ≤ a + b - 3`,
`brownCutTerm a b r (a + b - r) = if b ≤ r then (-1)^{b - 1} C(r - 1, b - 1) else 0`. -/
lemma brownCutTerm_last {a b r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr_lo : 3 ≤ r) (hrodd : Odd r) (hr_hi : r ≤ a + b - 3) :
    brownCutTerm a b r (a + b - r) =
      if b ≤ r then (-1 : ℤ) ^ (b - 1) * (Nat.choose (r - 1) (b - 1) : ℤ) else 0 := by
  simp only [brownCutTerm]
  have hq : quotAdmissible a b r (a + b - r) := Or.inl (by omega)
  rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
  by_cases hbr : b ≤ r
  · rw [ite_eq_left_iff.mpr (fun h => absurd hbr h)]
    have hx0 : zetaLetter a b (a + b - r) = false := zetaLetter_between (by omega) (by omega)
    have hx1 : zetaLetter a b (a + b - r + r + 1) = true := by
      have heq : a + b - r + r + 1 = a + b + 1 := by omega
      rw [heq]; simp [zetaLetter]
    have hmid : (List.range r).map (fun t => zetaLetter a b (a + b - r + 1 + t)) =
        List.replicate (r - b) false ++ true :: List.replicate (b - 1) false := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 _
        simp only [List.getElem_map, List.getElem_range]
        have hidx_lt : idx < r := by simp only [List.length_map, List.length_range] at h1; exact h1
        by_cases hlt : idx < r - b
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
            zetaLetter_between (by omega) (by omega)]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          by_cases heq : idx = r - b
          · subst heq
            simp only [Nat.sub_self, List.getElem_cons_zero]
            have hpos : a + b - r + 1 + (r - b) = a + 1 := by omega
            rw [hpos, zetaLetter_at_ap1]
          · have hget : (true :: List.replicate (b - 1) false)[idx - (r - b)]'
                (by simp only [List.length_cons, List.length_replicate]; omega) = false :=
              getElem_true_cons_replicate (by omega) (by omega)
            rw [hget]
            exact zetaLetter_after (by omega) (by omega)
    rw [leftFactorVal_zero_to_one (by omega : r - b < r) hx0 hx1 hmid]
    have hsign : (-1 : ℤ) ^ (r - b) = (-1 : ℤ) ^ (b - 1) := by
      have h := neg_one_pow_odd_sub hrodd (by omega : 1 ≤ b) hbr
      have hr1 : (-1 : ℤ) ^ r = -1 := hrodd.neg_one_pow
      rw [hr1] at h
      linarith
    have hch : Nat.choose (r - 1) (r - b) = Nat.choose (r - 1) (b - 1) := by
      rw [← Nat.choose_symm (by omega : r - b ≤ r - 1)]
      congr 1; omega
    rw [hsign, hch, neg_neg]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hbr)]
    have h0 := leftFactorVal_eq_zero_of_all_false (a := a) (b := b) (r := r) (p := a + b - r)
      (fun t ht => zetaLetter_after (by omega) (by omega))
    simpa [leftFactorVal] using h0

/-- Case `2 ≤ p ≤ a + b - r - 1`: EVERY intermediate cut vanishes identically! -/
lemma brownCutTerm_middle {a b r p : ℕ} (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (hr_lo : 3 ≤ r) (_hr_hi : r ≤ a + b - 3) (hp_lo : 2 ≤ p) (hp_hi : p ≤ a + b - r - 1) :
    brownCutTerm a b r p = 0 := by
  simp only [brownCutTerm]
  have hq : quotAdmissible a b r p := Or.inl (by omega)
  rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
  by_cases heq : zetaLetter a b p = zetaLetter a b (p + r + 1)
  · simp [leftFactorVal, heq]
  · by_cases hx0 : zetaLetter a b p = true
    · have hp_eq : p = a + 1 := by simp [zetaLetter] at hx0; omega
      have hgt : ∀ t < r, a + 2 ≤ p + 1 + t ∧ p + 1 + t ≤ a + b := fun t ht => by omega
      unfold leftFactorVal
      dsimp only
      rw [map_range_all_false (fun t ht => zetaLetter_after (hgt t ht).1 (hgt t ht).2),
        hx0, ite_eq_left_iff.mpr (fun h => absurd rfl h), replicate_false_reverse,
        findIdx_replicate_false_eq_length]
      simp
    · have hx0' : zetaLetter a b p = false := Bool.eq_false_iff.mpr hx0
      have hx1' : zetaLetter a b (p + r + 1) = true := by
        cases h : zetaLetter a b (p + r + 1)
        · rw [h] at heq; exact absurd hx0' heq
        · rfl
      have hp_eq : p + r + 1 = a + 1 := by
        simp [zetaLetter] at hx1'
        omega
      exact neg_eq_zero.mpr (leftFactorVal_eq_zero_of_all_false (a := a) (b := b) (r := r) (p := p)
        (fun t ht => zetaLetter_between (by omega) (by omega)))

/-- **Lemma 3.4 (General Brown Derivation Formula)**:
For all `a, b ≥ 3` and odd `r` with `3 ≤ r ≤ a + b - 3`,
`brownDR a b r = 1_{b ≤ r} · (-1)^{b - 1} C(r - 1, b - 1) + 1_{a ≤ r} · (-(-1)^{a - 1} C(r - 1, a - 1)) + δ_{a, r}`. -/
theorem lemma_3_1_brownDR_formula {a b r : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hr_lo : 3 ≤ r) (hrodd : Odd r) (hr_hi : r ≤ a + b - 3) :
    brownDR a b r =
      (if b ≤ r then (-1 : ℤ) ^ (b - 1) * (Nat.choose (r - 1) (b - 1) : ℤ) else 0)
      + (if a ≤ r then -((-1 : ℤ) ^ (a - 1) * (Nat.choose (r - 1) (a - 1) : ℤ)) else 0)
      + (if a = r then 1 else 0) := by
  unfold brownDR
  have hsplit : Finset.range (a + b - r + 1) =
      ((({0} : Finset ℕ) ∪ {1}) ∪ Finset.Icc 2 (a + b - r - 1)) ∪ {a + b - r} := by
    ext p
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj_last : Disjoint ((({0} : Finset ℕ) ∪ {1}) ∪ Finset.Icc 2 (a + b - r - 1)) {a + b - r} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_union, Finset.mem_Icc]
    rintro (⟨h | h⟩ | ⟨_, _⟩)
    · rw [Finset.mem_singleton] at h; omega
    · rw [Finset.mem_singleton] at h; omega
    · omega
  have hdisj_pair_mid : Disjoint (({0} : Finset ℕ) ∪ {1}) (Finset.Icc 2 (a + b - r - 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hp1 hp2
    omega
  have hdisj_01 : Disjoint ({0} : Finset ℕ) {1} := by decide
  rw [hsplit, Finset.sum_union hdisj_last, Finset.sum_union hdisj_pair_mid, Finset.sum_union hdisj_01]
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  have hmid0 : ∑ p ∈ Finset.Icc 2 (a + b - r - 1), brownCutTerm a b r p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    exact brownCutTerm_middle (by omega) (by omega) hr_lo hr_hi hp.1 hp.2
  rw [hmid0, brownCutTerm_zero ha hr_lo hr_hi, brownCutTerm_one (by omega) (by omega) hr_lo hrodd hr_hi,
    brownCutTerm_last (by omega) (by omega) hr_lo hrodd hr_hi]
  split_ifs <;> ring

/-- **Theorem 3.5 (Odd-Odd Specialization = Matrix `A^{(m)}`)**:
When `a = oddIdx m i`, `b = oddIdx m (revIdx m i) = 2m - a`, and `r = oddIdx m j` (`m ≥ 3`),
Brown's derivation `D_r(I^m(0; 1, 0^{a - 1}, 1, 0^{2m - a - 1}; 1)) = D_r ζ^m(2m - a, a)` evaluates to
**precisely** the `(i, j)`-entry of `matA m`! -/
theorem lemma_3_1_brownDR_eq_matA {m : ℕ} (hm : 3 ≤ m) (i j : Fin (m - 2)) :
    brownDR (oddIdx m i) (oddIdx m (revIdx m i)) (oddIdx m j) =
      ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℤ)
        - (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℤ))
      + (if oddIdx m i = oddIdx m j then 1 else 0) := by
  have ha : 3 ≤ oddIdx m i := oddIdx_ge_three m i
  have hb : 3 ≤ oddIdx m (revIdx m i) := oddIdx_ge_three m (revIdx m i)
  have hr_lo : 3 ≤ oddIdx m j := oddIdx_ge_three m j
  have hrodd : Odd (oddIdx m j) := ⟨j.1 + 1, by simp only [oddIdx]; omega⟩
  have heven_a : Even (oddIdx m i - 1) := ⟨i.1 + 1, by simp only [oddIdx]; omega⟩
  have heven_b : Even (oddIdx m (revIdx m i) - 1) := ⟨m - 2 - i.1, by simp only [oddIdx, revIdx]; omega⟩
  have hsum : oddIdx m i + oddIdx m (revIdx m i) = 2 * m := by
    have := oddIdx_revIdx hm i; omega
  have hr_hi : oddIdx m j ≤ oddIdx m i + oddIdx m (revIdx m i) - 3 := by
    rw [hsum]; simp only [oddIdx]; omega
  rw [lemma_3_1_brownDR_formula ha hb hr_lo hrodd hr_hi,
    heven_a.neg_one_pow, heven_b.neg_one_pow, oddIdx_compl_sub_one hm i]
  have hb_le : (if oddIdx m (revIdx m i) ≤ oddIdx m j
      then 1 * (Nat.choose (oddIdx m j - 1) (oddIdx m (revIdx m i) - 1) : ℤ) else 0) =
      (Nat.choose (oddIdx m j - 1) (oddIdx m (revIdx m i) - 1) : ℤ) := by
    split_ifs with h1
    · ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : oddIdx m j - 1 < oddIdx m (revIdx m i) - 1)]
      simp
  have ha_le : (if oddIdx m i ≤ oddIdx m j
      then -(1 * (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℤ)) else 0) =
      -(Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℤ) := by
    split_ifs with h2
    · ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : oddIdx m j - 1 < oddIdx m i - 1)]
      simp
  rw [hb_le, ha_le]
  ring

/-! ### Exact Quotient-Sequence Theorem for Brown's Coaction `D_r ζ^m(2m - a, a)` -/

/-- The exact quotient sequence `I^m(0; a_1, ..., a_p, a_{p+r+1}, ..., a_N; 1)` of Brown
Definition 4.4, including both endpoints `a_0 = 0` and `a_{N+1} = 1`. -/
def quotWord (a b r p : ℕ) : List Bool :=
  (false :: (List.range p).map (fun t => zetaLetter a b (1 + t))) ++
    ((List.range (a + b - (p + r))).map (fun t => zetaLetter a b (p + r + 1 + t))) ++ [true]

/-- The canonical single odd zeta word `I^m(0; 1, 0^{w - 1}; 1) = -ζ^m(w)` of weight `w ≥ 1`. -/
def singleOddZetaQuot (w : ℕ) : List Bool :=
  [false, true] ++ List.replicate (w - 1) false ++ [true]

/-- Exact cut term of Brown's coaction `D_r` restricted to the `singleOddZetaQuot (a + b - r)`
(`-ζ^m(a + b - r)`) component: it keeps cut `p` iff the quotient is admissible and its quotient
sequence equals `singleOddZetaQuot (a + b - r)`, multiplying `leftFactorVal = c_r^φ(I^L)` by the
single `-1` sign from `I^m(0; 1, 0^{a + b - r - 1}; 1) = -ζ^m(a + b - r)`. -/
def brownCoactionTerm (a b r p : ℕ) : ℤ :=
  if quotAdmissible a b r p ∧ quotWord a b r p = singleOddZetaQuot (a + b - r) then
    -leftFactorVal a b r p
  else 0

/-- Total Connes--Kreimer / Brown coaction coefficient for
`D_r(I^m(0; 1, 0^{a-1}, 1, 0^{b-1}; 1)) = D_r ζ^m(b, a)` summed over all cuts whose quotient
sequence is `singleOddZetaQuot (a + b - r)` (representing `-ζ^m(a + b - r)`). -/
def brownCoactionDR (a b r : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (a + b - r + 1), brownCoactionTerm a b r p

/-- Exact quotient-word lemma at `p = 0`: whenever `quotAdmissible a b r 0` holds (`a ≥ 3`),
we have `a = r` and `quotWord a b r 0 = singleOddZetaQuot (a + b - r)`. -/
lemma quotWord_zero {a b r : ℕ} (ha : 3 ≤ a) (hr_lo : 3 ≤ r) (hr_hi : r ≤ a + b - 3)
    (hq : quotAdmissible a b r 0) :
    a = r ∧ quotWord a b r 0 = singleOddZetaQuot (a + b - r) := by
  have har : a = r := by
    rcases hq with h | h
    · omega
    · by_cases hlt : r < a
      · rw [zetaLetter_between (by omega) (by omega)] at h; exact absurd h Bool.false_ne_true
      · by_cases hgt : a < r
        · rw [zetaLetter_after (by omega) (by omega)] at h; exact absurd h Bool.false_ne_true
        · omega
  subst har
  refine ⟨rfl, ?_⟩
  simp only [quotWord, singleOddZetaQuot, List.range_zero, List.map_nil, Nat.zero_add]
  have hsub : a + b - a = b := Nat.add_sub_cancel_left a b
  have hmap : (List.range b).map (fun t => zetaLetter a b (a + 1 + t)) =
      true :: List.replicate (b - 1) false := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 _
      have hidx : idx < b := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hi0 : idx = 0
      · subst hi0; simp [zetaLetter_at_ap1]
      · have hget : (true :: List.replicate (b - 1) false)[idx]'(by simp; omega) = false :=
          getElem_true_cons_replicate (by omega) (by omega)
        rw [hget]
        have : a + 1 + idx = (a + 2) + (idx - 1) := by omega
        rw [this, zetaLetter_after (by omega) (by omega)]
  rw [hsub, hmap]; simp

/-- Exact quotient-word lemma at `p = 1`: whenever `a ≤ r` (`3 ≤ a, b`, `3 ≤ r ≤ a + b - 3`),
`quotWord a b r 1 = singleOddZetaQuot (a + b - r)`. -/
lemma quotWord_one {a b r : ℕ} (_ha : 2 ≤ a) (har : a ≤ r) (_hr_hi : r ≤ a + b - 3) :
    quotWord a b r 1 = singleOddZetaQuot (a + b - r) := by
  simp only [quotWord, singleOddZetaQuot, List.range_one, List.map_cons, List.map_nil]
  rw [zetaLetter_at_one]
  have hzeros : (List.range (a + b - (1 + r))).map (fun t => zetaLetter a b (1 + r + 1 + t)) =
      List.replicate (a + b - (1 + r)) false := by
    apply List.ext_getElem
    · simp
    · intro idx h1 _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hidx : idx < a + b - (1 + r) := by simp at h1; exact h1
      exact zetaLetter_after (by omega) (by omega)
  rw [hzeros]
  have hsub : a + b - (1 + r) = a + b - r - 1 := by omega
  rw [hsub]

/-- Exact quotient-word lemma at `p = a + b - r`: whenever `b ≤ r` (`3 ≤ a, b`, `3 ≤ r ≤ a + b - 3`),
`quotWord a b r (a + b - r) = singleOddZetaQuot (a + b - r)`. -/
lemma quotWord_last {a b r : ℕ} (_ha : 2 ≤ a) (_hb : 2 ≤ b) (_hr_lo : 3 ≤ r)
    (_hr_hi : r ≤ a + b - 3) (_hbr : b ≤ r) :
    quotWord a b r (a + b - r) = singleOddZetaQuot (a + b - r) := by
  simp only [quotWord, singleOddZetaQuot]
  have hz0 : a + b - (a + b - r + r) = 0 := by omega
  rw [hz0, List.range_zero, List.map_nil, List.append_nil]
  have hmap : (List.range (a + b - r)).map (fun t => zetaLetter a b (1 + t)) =
      true :: List.replicate (a + b - r - 1) false := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 _
      have hidx : idx < a + b - r := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hi0 : idx = 0
      · subst hi0; simp [zetaLetter_at_one]
      · have hget : (true :: List.replicate (a + b - r - 1) false)[idx]'(by simp; omega) = false :=
          getElem_true_cons_replicate (by omega) (by omega)
        rw [hget]
        exact zetaLetter_between (by omega) (by omega)
  rw [hmap]; congr 2

/-- **Exact Coaction Theorem (Lemma 3.4(a))**: For all `a, b ≥ 2` and odd `3 ≤ r ≤ a + b - 3`,
every admissible cut with nonzero `leftFactorVal` produces the exact single odd zeta
quotient `singleOddZetaQuot (a + b - r)`, hence `brownCoactionTerm a b r p = brownCutTerm a b r p`. -/
theorem brownCoactionTerm_eq_brownCutTerm {a b r p : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr_lo : 3 ≤ r) (hrodd : Odd r) (hr_hi : r ≤ a + b - 3) (hp : p ≤ a + b - r) :
    brownCoactionTerm a b r p = brownCutTerm a b r p := by
  simp only [brownCoactionTerm, brownCutTerm]
  by_cases hq : quotAdmissible a b r p
  · by_cases hp0 : p = 0
    · subst hp0
      by_cases ha3 : 3 ≤ a
      · rcases quotWord_zero ha3 hr_lo hr_hi hq with ⟨_, hqw⟩
        simp [hq, hqw]
      · exfalso
        have ha2 : a = 2 := by omega
        subst ha2
        rcases hq with h | h
        · omega
        · rw [zetaLetter_after (a := 2) (b := b) (k := r + 1) (by omega) (by omega)] at h
          exact Bool.false_ne_true h
    · by_cases hp1 : p = 1
      · subst hp1
        have hval := brownCutTerm_one ha hb hr_lo hrodd hr_hi
        simp only [brownCutTerm, hq, ↓reduceIte] at hval ⊢
        rw [hval]
        by_cases har : a ≤ r
        · have hqw := quotWord_one ha har hr_hi
          simp [hqw, har]
        · simp [har]
      · by_cases hplast : p = a + b - r
        · subst hplast
          have hval := brownCutTerm_last ha hb hr_lo hrodd hr_hi
          simp only [brownCutTerm, hq, ↓reduceIte] at hval ⊢
          rw [hval]
          by_cases hbr : b ≤ r
          · have hqw := quotWord_last ha hb hr_lo hr_hi hbr
            simp [hqw, hbr]
          · simp [hbr]
        · have hp_lo : 2 ≤ p := by omega
          have hp_hi : p ≤ a + b - r - 1 := by omega
          have hmid := brownCutTerm_middle ha hb hr_lo hr_hi hp_lo hp_hi
          simp only [brownCutTerm, hq, ↓reduceIte] at hmid ⊢
          rw [hmid]
          simp
  · simp [hq]

/-- Exact Coaction-Matrix Identity (Theorem 3.5): for every `m ≥ 3` and `i, j : Fin (m - 2)`,
Brown's coaction `D_r(I^m(0; 1, 0^{a - 1}, 1, 0^{2m - a - 1}; 1)) = D_r ζ^m(2m - a, a)` evaluated
with Brown's normalized coefficient `c_r^φ` on the left (incorporating the `-1` sign from
`I^L(0; 1, 0^{r - 1}; 1) = -ζ^L(r)` inside `leftFactorVal`) and negated by the `-1` sign from
`I^m(0; 1, 0^{2m - r - 1}; 1) = -ζ^m(2m - r)` on the right equals
**precisely** `(matA m i j : ℤ)` — in particular, every nonzero cut has exact quotient word
`singleOddZetaQuot (2m - r)` (`-ζ^m(2m - r)`). -/
theorem brownCoactionDR_eq_matA {m : ℕ} (hm : 3 ≤ m) (i j : Fin (m - 2)) :
    brownCoactionDR (oddIdx m i) (oddIdx m (revIdx m i)) (oddIdx m j) =
      ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℤ)
        - (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℤ))
      + (if oddIdx m i = oddIdx m j then 1 else 0) := by
  have ha : 3 ≤ oddIdx m i := oddIdx_ge_three m i
  have hb : 3 ≤ oddIdx m (revIdx m i) := oddIdx_ge_three m (revIdx m i)
  have hr_lo : 3 ≤ oddIdx m j := oddIdx_ge_three m j
  have hrodd : Odd (oddIdx m j) := ⟨j.1 + 1, by simp only [oddIdx]; omega⟩
  have hsum : oddIdx m i + oddIdx m (revIdx m i) = 2 * m := by
    have := oddIdx_revIdx hm i; omega
  have hr_hi : oddIdx m j ≤ oddIdx m i + oddIdx m (revIdx m i) - 3 := by
    rw [hsum]; simp only [oddIdx]; omega
  unfold brownCoactionDR
  have hcongr : ∑ p ∈ Finset.range (oddIdx m i + oddIdx m (revIdx m i) - oddIdx m j + 1),
      brownCoactionTerm (oddIdx m i) (oddIdx m (revIdx m i)) (oddIdx m j) p =
      ∑ p ∈ Finset.range (oddIdx m i + oddIdx m (revIdx m i) - oddIdx m j + 1),
      brownCutTerm (oddIdx m i) (oddIdx m (revIdx m i)) (oddIdx m j) p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    exact brownCoactionTerm_eq_brownCutTerm (by omega) (by omega) hr_lo hrodd hr_hi (by omega)
  rw [hcongr]
  exact lemma_3_1_brownDR_eq_matA hm i j

/-- Exact even-even row evaluation for `a = 2, b = 2m - 2` (`ζ^m(2m - 2, 2)`):
for all `m ≥ 3` and odd `r ∈ {3, 5, ..., 2m - 3}`, Brown's derivation gives `r - 1`
with exact quotient word `ζ^m(2m - r)`. -/
theorem brownCoactionDR_even_endpoints {m : ℕ} (hm : 3 ≤ m) (j : Fin (m - 2)) :
    let r := oddIdx m j
    brownCoactionDR 2 (2 * m - 2) r = (r - 1 : ℤ) ∧
    brownCoactionDR (2 * m - 2) 2 r = -((r - 1 : ℤ)) := by
  intro r
  have hr_lo : 3 ≤ r := oddIdx_ge_three m j
  have hrodd : Odd r := ⟨j.1 + 1, by simp only [r, oddIdx]; omega⟩
  have hr_hi : r ≤ 2 * m - 3 := by simp only [r, oddIdx]; omega
  have hsum_eq : 2 + (2 * m - 2) = 2 * m := by omega
  have hq1 : quotAdmissible 2 (2 * m - 2) r 1 := Or.inl le_rfl
  have hqw1 : quotWord 2 (2 * m - 2) r 1 = singleOddZetaQuot (2 + (2 * m - 2) - r) := by
    simp only [quotWord, singleOddZetaQuot, List.range_one, List.map_cons, List.map_nil]
    rw [zetaLetter_at_one]
    have hzeros : (List.range (2 + (2 * m - 2) - (1 + r))).map
        (fun t => zetaLetter 2 (2 * m - 2) (1 + r + 1 + t)) =
        List.replicate (2 + (2 * m - 2) - (1 + r)) false := by
      apply List.ext_getElem
      · simp
      · intro idx h1 _
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        have hidx : idx < 2 + (2 * m - 2) - (1 + r) := by simp at h1; exact h1
        exact zetaLetter_after (by omega) (by omega)
    rw [hzeros]
    have hsub : 2 + (2 * m - 2) - (1 + r) = 2 + (2 * m - 2) - r - 1 := by omega
    rw [hsub]
  have h1 : brownCoactionDR 2 (2 * m - 2) r = (r - 1 : ℤ) := by
    unfold brownCoactionDR
    rw [Finset.sum_eq_single 1]
    · have hcond1 : quotAdmissible 2 (2 * m - 2) r 1 ∧
          quotWord 2 (2 * m - 2) r 1 = singleOddZetaQuot (2 + (2 * m - 2) - r) := ⟨hq1, hqw1⟩
      rw [brownCoactionTerm, ite_eq_left_iff.mpr (fun h => absurd hcond1 h)]
      unfold leftFactorVal
      dsimp only
      have hx0 : zetaLetter 2 (2 * m - 2) 1 = true := zetaLetter_at_one
      have hx1 : zetaLetter 2 (2 * m - 2) (1 + r + 1) = false := by
        have : 1 + r + 1 = 2 + 2 + (r - 2) := by omega
        rw [this]; exact zetaLetter_after (by omega) (by omega)
      have hfeq : ¬ (zetaLetter 2 (2 * m - 2) 1 = zetaLetter 2 (2 * m - 2) (1 + r + 1)) := by
        rw [hx0, hx1]; decide
      have hmid : (List.range r).map (fun t => zetaLetter 2 (2 * m - 2) (1 + 1 + t)) =
          false :: true :: List.replicate (r - 2) false := by
        apply List.ext_getElem
        · simp; omega
        · intro idx hi _
          have hidx : idx < r := by simp at hi; exact hi
          simp only [List.getElem_map, List.getElem_range]
          by_cases h0 : idx = 0
          · subst h0; simp [zetaLetter]; omega
          · by_cases h1' : idx = 1
            · subst h1'; simp only [Nat.reduceAdd, List.getElem_cons_succ,
                List.getElem_cons_zero, zetaLetter_at_ap1]
            · have hgt : (false :: true :: List.replicate (r - 2) false)[idx]'(by simp; omega) = false := by
                cases idx with
                | zero => exact absurd rfl h0
                | succ k =>
                  cases k with
                  | zero => exact absurd rfl h1'
                  | succ k' => simp [List.getElem_replicate]
              rw [hgt]
              exact zetaLetter_after (a := 2) (b := 2 * m - 2) (by omega) (by omega)
      have hrev : (false :: true :: List.replicate (r - 2) false).reverse =
          List.replicate (r - 2) false ++ true :: List.replicate 1 false := by
        rw [List.reverse_cons, List.reverse_cons, List.reverse_replicate, List.append_assoc]; rfl
      rw [ite_eq_right_iff.mpr (fun h => absurd h hfeq), hmid, hx0,
        ite_eq_left_iff.mpr (fun h => absurd rfl h), hrev, findIdx_replicate_false_true_replicate_false]
      have hlen : r - 2 < r := by omega
      have hcnt := count_true_replicate_false_true_replicate_false (r - 2) 1
      simp only [hlen, hcnt, and_self, ↓reduceIte]
      have hsign := neg_one_pow_odd_sub hrodd (by omega : 1 ≤ 2) (by omega : 2 ≤ r)
      have hch : Nat.choose (r - 1) (r - 2) = r - 1 := by
        rw [← Nat.choose_symm (by omega : r - 2 ≤ r - 1)]
        have : r - 1 - (r - 2) = 1 := by omega
        rw [this, Nat.choose_one_right]
      have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
      rw [← mul_assoc, hsign, hch, hcast]; ring
    · intro p hp hne
      simp only [Finset.mem_range] at hp
      have hp_le : p ≤ 2 + (2 * m - 2) - r := by omega
      rw [brownCoactionTerm]
      by_cases hcond : quotAdmissible 2 (2 * m - 2) r p ∧
          quotWord 2 (2 * m - 2) r p = singleOddZetaQuot (2 + (2 * m - 2) - r)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        by_cases hp_ge3 : 3 ≤ p
        · exact neg_eq_zero.mpr (leftFactorVal_eq_zero_of_all_false (a := 2) (b := 2 * m - 2) (r := r) (p := p)
            (fun t ht => zetaLetter_after (a := 2) (b := 2 * m - 2) (by omega) (by omega)))
        · have hx0 : zetaLetter 2 (2 * m - 2) p = false := by
            by_cases hp0 : p = 0
            · subst hp0; exact zetaLetter_lt_one
            · have hp2 : p = 2 := by omega
              subst hp2; exact zetaLetter_between le_rfl le_rfl
          have hx1 : zetaLetter 2 (2 * m - 2) (p + r + 1) = false := by
            have h1' : 4 ≤ p + r + 1 := by omega
            have h2' : p + r + 1 ≤ 2 + (2 * m - 2) := by omega
            exact zetaLetter_after h1' h2'
          unfold leftFactorVal
          dsimp only
          rw [hx0, hx1]; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hqL : quotAdmissible (2 * m - 2) 2 r (2 * m - r) := Or.inl (by omega)
  have hqwL : quotWord (2 * m - 2) 2 r (2 * m - r) = singleOddZetaQuot (2 * m - 2 + 2 - r) := by
    simp only [quotWord, singleOddZetaQuot]
    have hz0 : 2 * m - 2 + 2 - (2 * m - r + r) = 0 := by omega
    rw [hz0, List.range_zero, List.map_nil, List.append_nil]
    have hmap : (List.range (2 * m - r)).map (fun t => zetaLetter (2 * m - 2) 2 (1 + t)) =
        true :: List.replicate (2 * m - r - 1) false := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 _
        have hidx : idx < 2 * m - r := by simp at h1; exact h1
        simp only [List.getElem_map, List.getElem_range]
        by_cases hi0 : idx = 0
        · subst hi0; simp [zetaLetter_at_one]
        · have hget : (true :: List.replicate (2 * m - r - 1) false)[idx]'(by simp; omega) = false :=
            getElem_true_cons_replicate (by omega) (by omega)
          rw [hget]
          exact zetaLetter_between (by omega) (by omega)
    have hsub : 2 * m - 2 + 2 - r = 2 * m - r := by omega
    rw [hmap, hsub]; rfl
  have h2 : brownCoactionDR (2 * m - 2) 2 r = -((r - 1 : ℤ)) := by
    unfold brownCoactionDR
    rw [Finset.sum_eq_single (2 * m - r)]
    · have hcondL : quotAdmissible (2 * m - 2) 2 r (2 * m - r) ∧
          quotWord (2 * m - 2) 2 r (2 * m - r) = singleOddZetaQuot (2 * m - 2 + 2 - r) := ⟨hqL, hqwL⟩
      rw [brownCoactionTerm, ite_eq_left_iff.mpr (fun h => absurd hcondL h)]
      unfold leftFactorVal
      dsimp only
      have hx0 : zetaLetter (2 * m - 2) 2 (2 * m - r) = false := zetaLetter_between (by omega) (by omega)
      have hx1 : zetaLetter (2 * m - 2) 2 (2 * m - r + r + 1) = true := by
        have heq : 2 * m - r + r + 1 = 2 * m - 2 + 2 + 1 := by omega
        rw [heq]; simp [zetaLetter]
      have hrep1 : [false] = List.replicate 1 false := rfl
      have hmid : (List.range r).map (fun t => zetaLetter (2 * m - 2) 2 (2 * m - r + 1 + t)) =
          List.replicate (r - 2) false ++ true :: List.replicate 1 false := by
        rw [← hrep1]
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 _
          have hidx : idx < r := by simp at h1; exact h1
          simp only [List.getElem_map, List.getElem_range]
          by_cases hlt : idx < r - 2
          · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            exact zetaLetter_between (by omega) (by omega)
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate]
            by_cases heq : idx = r - 2
            · subst heq; simp only [Nat.sub_self, List.getElem_cons_zero]
              have : 2 * m - r + 1 + (r - 2) = 2 * m - 2 + 1 := by omega
              rw [this, zetaLetter_at_ap1]
            · have hlast : idx = r - 1 := by omega
              subst hlast
              have hget : (true :: [false])[r - 1 - (r - 2)]'(by simp; omega) = false := by
                have heq1 : r - 1 - (r - 2) = 1 := by omega
                simp [heq1]
              rw [hget]
              exact zetaLetter_after (by omega) (by omega)
      have hfeq : ¬ (zetaLetter (2 * m - 2) 2 (2 * m - r) =
          zetaLetter (2 * m - 2) 2 (2 * m - r + r + 1)) := by rw [hx0, hx1]; decide
      rw [ite_eq_right_iff.mpr (fun h => absurd h hfeq), hmid, hx0,
        ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true),
        findIdx_replicate_false_true_replicate_false]
      have hlen : r - 2 < r := by omega
      have hcnt := count_true_replicate_false_true_replicate_false (r - 2) 1
      simp only [hlen, hcnt, and_self, ↓reduceIte, Bool.false_eq_true]
      have hch2 : Nat.choose (r - 1) (r - 2) = r - 1 := by
        rw [← Nat.choose_symm (by omega : r - 2 ≤ r - 1)]
        have : r - 1 - (r - 2) = 1 := by omega
        rw [this, Nat.choose_one_right]
      have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
      rw [hch2, hcast]
      rcases hrodd with ⟨k, hk⟩
      have heq_k : r - 2 = 2 * (k - 1) + 1 := by omega
      have hodd_k : Odd (r - 2) := ⟨k - 1, heq_k⟩
      rw [hodd_k.neg_one_pow]; ring
    · intro p hp hne
      simp only [Finset.mem_range] at hp
      rw [brownCoactionTerm]
      by_cases hcond : quotAdmissible (2 * m - 2) 2 r p ∧
          quotWord (2 * m - 2) 2 r p = singleOddZetaQuot (2 * m - 2 + 2 - r)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        by_cases hp0 : p = 0
        · subst hp0
          unfold leftFactorVal
          dsimp only
          have hx0 : zetaLetter (2 * m - 2) 2 0 = false := zetaLetter_lt_one
          have hx1 : zetaLetter (2 * m - 2) 2 (0 + r + 1) = false := zetaLetter_between (by omega) (by omega)
          rw [hx0, hx1]; simp
        · by_cases hp1 : p ≤ 2 * m - 2 - r
          · exact neg_eq_zero.mpr (leftFactorVal_eq_zero_of_all_false (a := 2 * m - 2) (b := 2) (r := r) (p := p)
              (fun t ht => zetaLetter_between (by omega) (by omega)))
          · have hpeq : p = 2 * m - 1 - r := by omega
            subst hpeq
            unfold leftFactorVal
            dsimp only
            have hx0 : zetaLetter (2 * m - 2) 2 (2 * m - 1 - r) = false :=
              zetaLetter_between (by omega) (by omega)
            have hx1 : zetaLetter (2 * m - 2) 2 (2 * m - 1 - r + r + 1) = false :=
              zetaLetter_after (by omega) (by omega)
            rw [hx0, hx1]; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  exact ⟨h1, h2⟩

/-- **General Even-Even Coaction Formula**:
For ALL even integers `a, b ≥ 2` with `a + b = 2m` (`m ≥ 3`) and every odd `r ∈ {3, 5, ..., 2m - 3}`,
every cut `p ≥ 1` of Brown's coaction has exact single odd zeta quotient `singleOddZetaQuot (2m - r)`
(while the `p = 0` cut vanishes both in admissibility and in `leftFactorVal`), and the total
coaction sum equals `C(r - 1, a - 1) - C(r - 1, b - 1)` (matching Memlouk Theorem 7.3(2)). -/
theorem brownCoactionDR_even {m a b r : ℕ} (ha : 2 ≤ a) (ha_even : Even a)
    (hb : 2 ≤ b) (hab : a + b = 2 * m) (hr_lo : 3 ≤ r) (hrodd : Odd r) (hr_hi : r ≤ 2 * m - 3) :
    brownCoactionDR a b r =
      (Nat.choose (r - 1) (a - 1) : ℤ) - (Nat.choose (r - 1) (b - 1) : ℤ) := by
  have hr_hi' : r ≤ a + b - 3 := by omega
  have hne_ar : a ≠ r := by
    rcases ha_even with ⟨ka, hka⟩
    rcases hrodd with ⟨kr, hkr⟩
    omega
  have hnq0 : ¬ quotAdmissible a b r 0 := by
    rintro (h | h)
    · omega
    · by_cases hlt : r < a
      · rw [zetaLetter_between (a := a) (b := b) (k := r + 1) (by omega) (by omega)] at h
        exact Bool.false_ne_true h
      · by_cases hgt : a < r
        · rw [zetaLetter_after (a := a) (b := b) (k := r + 1) (by omega) (by omega)] at h
          exact Bool.false_ne_true h
        · exact hne_ar (by omega)
  have h0 : brownCoactionTerm a b r 0 = 0 := by
    simp only [brownCoactionTerm, hnq0, false_and, ↓reduceIte]
  have hcut0 : brownCutTerm a b r 0 = 0 := by
    simp only [brownCutTerm, hnq0, ↓reduceIte]
  have hpos : ∑ p ∈ Finset.range (a + b - r + 1), brownCoactionTerm a b r p =
      ∑ p ∈ Finset.range (a + b - r + 1), brownCutTerm a b r p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    by_cases hp0 : p = 0
    · subst hp0; rw [h0, hcut0]
    · exact brownCoactionTerm_eq_brownCutTerm ha hb hr_lo hrodd hr_hi' (by omega)
  unfold brownCoactionDR
  rw [hpos]
  have hsplit : Finset.range (a + b - r + 1) =
      {0} ∪ ({1} ∪ (Finset.Ico 2 (a + b - r) ∪ {a + b - r})) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hd1 : Disjoint ({0} : Finset ℕ) ({1} ∪ (Finset.Ico 2 (a + b - r) ∪ {a + b - r})) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_Ico]; omega
  have hd2 : Disjoint ({1} : Finset ℕ) (Finset.Ico 2 (a + b - r) ∪ {a + b - r}) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_Ico]; omega
  have hd3 : Disjoint (Finset.Ico 2 (a + b - r)) ({a + b - r} : Finset ℕ) := by
    simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
    hcut0, brownCutTerm_one ha hb hr_lo hrodd hr_hi',
    brownCutTerm_last ha hb hr_lo hrodd hr_hi']
  have hmid0 : ∑ x ∈ Finset.Ico 2 (a + b - r), brownCutTerm a b r x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      simp only [Finset.mem_Ico] at hx
      exact brownCutTerm_middle ha hb hr_lo hr_hi' hx.1 (by omega)
  rw [hmid0, zero_add]
  have ha1 : (-1 : ℤ) ^ (a - 1) = -1 := by
    rcases ha_even with ⟨ka, hka⟩
    have hodd : Odd (a - 1) := ⟨ka - 1, by omega⟩
    exact hodd.neg_one_pow
  have hb1 : (-1 : ℤ) ^ (b - 1) = -1 := by
    rcases ha_even with ⟨ka, hka⟩
    have hodb_eq : b - 1 = 2 * (m - ka - 1) + 1 := by omega
    have hodb : Odd (b - 1) := ⟨m - ka - 1, hodb_eq⟩
    exact hodb.neg_one_pow
  have hle_a : (if a ≤ r then -((-1 : ℤ) ^ (a - 1) * (Nat.choose (r - 1) (a - 1) : ℤ)) else 0) =
      (Nat.choose (r - 1) (a - 1) : ℤ) := by
    split_ifs with h1
    · rw [ha1]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : r - 1 < a - 1)]; simp
  have hle_b : (if b ≤ r then (-1 : ℤ) ^ (b - 1) * (Nat.choose (r - 1) (b - 1) : ℤ) else 0) =
      -(Nat.choose (r - 1) (b - 1) : ℤ) := by
    split_ifs with h2
    · rw [hb1]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : r - 1 < b - 1)]; simp
  rw [hle_a, hle_b]; ring

/-- **Unified Full-Index Brown Coaction Theorem (Theorem 3.7, combining Theorem 3.5 + Proposition 3.6)**:
For EVERY `m ≥ 3`, EVERY convergent double zeta index `a = k + 2 ∈ {2, 3, ..., 2m - 2}`
(both odd and even!), and EVERY odd target `r = oddIdx m j ∈ O_m`, we have
`brownDR a (2m - a) r = brownCoactionDR a (2m - a) r`, and its exact rational value equals
the `(k, j)`-entry of the full-index matrix `matM m`. -/
theorem brownCoactionDR_all_eq_matM {m : ℕ} (hm : 3 ≤ m) (k : Fin (2 * m - 3)) (j : Fin (m - 2)) :
    (brownDR (k.1 + 2) (2 * m - (k.1 + 2)) (oddIdx m j) =
      brownCoactionDR (k.1 + 2) (2 * m - (k.1 + 2)) (oddIdx m j)) ∧
    ((brownCoactionDR (k.1 + 2) (2 * m - (k.1 + 2)) (oddIdx m j) : ℚ) = matM m k j) := by
  set a := k.1 + 2
  set b := 2 * m - a
  set r := oddIdx m j
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hab : a + b = 2 * m := by omega
  have hr_lo : 3 ≤ r := oddIdx_ge_three m j
  have hrodd : Odd r := ⟨j.1 + 1, by simp only [r, oddIdx]; omega⟩
  have hr_hi : r ≤ a + b - 3 := by rw [hab]; simp only [r, oddIdx]; omega
  have hcut : ∀ p ∈ Finset.range (a + b - r + 1), brownCutTerm a b r p = brownCoactionTerm a b r p := by
    intro p hp
    simp only [Finset.mem_range] at hp
    by_cases hp0 : p = 0
    · subst hp0
      by_cases ha_odd : a % 2 = 1
      · have ha3 : 3 ≤ a := by omega
        by_cases har : a = r
        · have hqw : quotWord a b r 0 = singleOddZetaQuot (a + b - r) :=
            (quotWord_zero ha3 hr_lo hr_hi (Or.inr (by rw [har]; exact zetaLetter_at_ap1))).2
          have hq : quotAdmissible a b r 0 := Or.inr (by rw [har]; exact zetaLetter_at_ap1)
          simp only [brownCutTerm, brownCoactionTerm, hq, hqw, and_self, ↓reduceIte]
        · have hnq : ¬ quotAdmissible a b r 0 := by
            rintro (h | h)
            · omega
            · by_cases hlt : r < a
              · rw [zetaLetter_between (by omega) (by omega)] at h; exact Bool.false_ne_true h
              · rw [zetaLetter_after (by omega) (by omega)] at h; exact Bool.false_ne_true h
          simp only [brownCutTerm, brownCoactionTerm, hnq, false_and, ↓reduceIte]
      · have ha_even : Even a := Nat.even_iff.mpr (by omega)
        have hnq : ¬ quotAdmissible a b r 0 := by
          rintro (h | h)
          · omega
          · by_cases hlt : r < a
            · rw [zetaLetter_between (by omega) (by omega)] at h; exact Bool.false_ne_true h
            · by_cases hgt : a < r
              · rw [zetaLetter_after (by omega) (by omega)] at h; exact Bool.false_ne_true h
              · rcases ha_even with ⟨ka, hka⟩; rcases hrodd with ⟨kr, hkr⟩; omega
        simp only [brownCutTerm, brownCoactionTerm, hnq, false_and, ↓reduceIte]
    · exact (brownCoactionTerm_eq_brownCutTerm ha2 hb2 hr_lo hrodd hr_hi (by omega)).symm
  have hDR_eq : brownDR a b r = brownCoactionDR a b r := by
    unfold brownDR brownCoactionDR
    exact Finset.sum_congr rfl hcut
  refine ⟨hDR_eq, ?_⟩
  by_cases ha_odd : a % 2 = 1
  · have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    rw [← hDR_eq, lemma_3_1_brownDR_formula ha3 hb3 hr_lo hrodd hr_hi]
    have heven_a : Even (a - 1) := ⟨a / 2, by omega⟩
    have heven_b : Even (b - 1) := ⟨b / 2, by omega⟩
    rw [heven_a.neg_one_pow, heven_b.neg_one_pow]
    have h1 : ((if b ≤ r then 1 * (Nat.choose (r - 1) (b - 1) : ℤ) else 0 : ℤ) : ℚ) =
        (Nat.choose (r - 1) (b - 1) : ℚ) := by
      split_ifs with h
      · simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : r - 1 < b - 1)]; simp
    have h2 : ((if a ≤ r then -(1 * (Nat.choose (r - 1) (a - 1) : ℤ)) else 0 : ℤ) : ℚ) =
        -(Nat.choose (r - 1) (a - 1) : ℚ) := by
      split_ifs with h
      · simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : r - 1 < a - 1)]; simp
    have h3 : ((if a = r then (1 : ℤ) else 0 : ℤ) : ℚ) = if a = r then 1 else 0 := by
      split_ifs <;> simp
    simp only [Int.cast_add, h1, h2, h3, matM]
    have hb_sub : b - 1 = 2 * m - a - 1 := by omega
    rw [hb_sub]
    split_ifs <;> ring
  · have ha_even : Even a := Nat.even_iff.mpr (by omega)
    have hr_le : r ≤ 2 * m - 3 := by simp only [r, oddIdx]; omega
    rw [brownCoactionDR_even ha2 ha_even hb2 hab hr_lo hrodd hr_le]
    have hb_sub : b - 1 = 2 * m - a - 1 := by omega
    simp only [Int.cast_sub, Int.cast_natCast, hb_sub, matM, ha_odd, ↓reduceIte, a, r]

/-! ### Explicit Machine-Checked Word-Basis Kernel Theorem on Brown's Space `U_{2m}` -/

/-- All ordered lists of odd integers `≥ 3` summing to `N` (with `N = 0` or `N ≥ 2`),
indexing the odd-letter words of Brown's shuffle algebra `U' = ℚ⟨f_3, f_5, ...⟩`. -/
def uOddWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => ∅
  | 2 => ∅
  | n + 3 =>
      (Finset.range (n / 2 + 1)).biUnion fun t =>
        let r := 2 * t + 3
        (uOddWords (n + 3 - r)).image (r :: ·)
decreasing_by omega

/-- Sum of elements in a list of natural numbers. -/
def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

lemma mem_uOddWords_iff {N : ℕ} {u : List ℕ} :
    u ∈ uOddWords N ↔ listSum u = N ∧ ∀ x ∈ u, 3 ≤ x ∧ x % 2 = 1 := by
  induction N using Nat.strongRecOn generalizing u with
  | ind N ih =>
    match N with
    | 0 =>
      cases u with
      | nil => simp [uOddWords, listSum]
      | cons x xs =>
        have hne : x :: xs ∉ uOddWords 0 := by simp [uOddWords]
        simp only [hne, false_iff, not_and]
        intro hsum hmem
        have hx := hmem x (List.mem_cons_self ..)
        cases xs <;> simp [listSum] at hsum <;> omega
    | 1 =>
      cases u with
      | nil => simp [uOddWords, listSum]
      | cons x xs =>
        have hne : x :: xs ∉ uOddWords 1 := by simp [uOddWords]
        simp only [hne, false_iff, not_and]
        intro hsum hmem
        have hx := hmem x (List.mem_cons_self ..)
        cases xs <;> simp [listSum] at hsum <;> omega
    | 2 =>
      cases u with
      | nil => simp [uOddWords, listSum]
      | cons x xs =>
        have hne : x :: xs ∉ uOddWords 2 := by simp [uOddWords]
        simp only [hne, false_iff, not_and]
        intro hsum hmem
        have hx := hmem x (List.mem_cons_self ..)
        cases xs <;> simp [listSum] at hsum <;> omega
    | n + 3 =>
      cases u with
      | nil =>
        simp only [uOddWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          reduceCtorEq, and_false, exists_const, false_iff]
        intro h; simp [listSum] at h
      | cons x xs =>
        simp only [uOddWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨t, ht, v, hv, heq⟩
          rcases List.cons.inj heq with ⟨hx_eq, hv_eq⟩
          subst hx_eq; subst hv_eq
          rw [ih (n + 3 - (2 * t + 3)) (by omega)] at hv
          simp only [listSum, List.mem_cons, forall_eq_or_imp] at hv ⊢
          exact ⟨by omega, ⟨by omega, by omega⟩, hv.2⟩
        · rintro ⟨hsum, hmem⟩
          have hx : 3 ≤ x ∧ x % 2 = 1 := hmem x (List.mem_cons_self ..)
          have hsum' : x + listSum xs = n + 3 := hsum
          have hxs : listSum xs = n + 3 - x ∧ ∀ y ∈ xs, 3 ≤ y ∧ y % 2 = 1 :=
            ⟨by omega, fun y hy => hmem y (List.mem_cons_of_mem x hy)⟩
          have ht_lt : (x - 3) / 2 < n / 2 + 1 := by omega
          have hxeq : 2 * ((x - 3) / 2) + 3 = x := by omega
          refine ⟨(x - 3) / 2, ht_lt, xs, ?_, by rw [hxeq]⟩
          rw [hxeq, ih (n + 3 - x) (by omega)]
          exact hxs

/-- The finite word basis of Brown's weight-`N` space `U_N = ℚ⟨f_3, f_5, ...⟩ ⊗ ℚ[f_2]`:
each pair `(a, u)` represents the basis monomial `f_2^a ⊗ f_{u_1} ... f_{u_k}`. -/
noncomputable def uTotalWords (N : ℕ) : Finset (ℕ × List ℕ) :=
  ((Finset.range (N / 2 + 1)).filter (fun a => N - 2 * a ≠ 1)).biUnion fun a =>
    (uOddWords (N - 2 * a)).image (fun u => (a, u))

/-- Complete characterization of the word basis of `U_N`: `2 * a + listSum u = N` and every letter
of `u` is an odd integer `≥ 3`. -/
theorem mem_uTotalWords_iff {N a : ℕ} {u : List ℕ} :
    (a, u) ∈ uTotalWords N ↔ 2 * a + listSum u = N ∧ ∀ x ∈ u, 3 ≤ x ∧ x % 2 = 1 := by
  simp only [uTotalWords, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ⟨_, _⟩, u', hu', rfl, rfl⟩
    rw [mem_uOddWords_iff] at hu'
    exact ⟨by omega, hu'.2⟩
  · rintro ⟨hsum, hodd⟩
    have hne1 : N - 2 * a ≠ 1 := by
      cases u with
      | nil => simp only [listSum] at hsum; omega
      | cons x xs =>
        have hx := hodd x (List.mem_cons_self ..)
        simp only [listSum] at hsum; omega
    refine ⟨a, ⟨by omega, hne1⟩, u, ?_, rfl, rfl⟩
    rw [mem_uOddWords_iff]
    exact ⟨by omega, hodd⟩

/-- The weight-`2m` pure even word `(m, [])` representing `f_2^m` (proportional to `f_{2m} = b_m f_2^m`). -/
def f2mWord {m : ℕ} : uTotalWords (2 * m) :=
  ⟨(m, []), (mem_uTotalWords_iff (N := 2 * m) (a := m) (u := [])).mpr ⟨by simp [listSum], by simp⟩⟩

/-- The odd-odd length-2 basis word `(0, [r_i, 2m - r_i])` representing `f_{r_i} f_{2m - r_i}` (`r_i = 2i + 3`). -/
noncomputable def oddPairWord {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) : uTotalWords (2 * m) :=
  let r := oddIdx m i
  let s := 2 * m - r
  ⟨(0, [r, s]), (mem_uTotalWords_iff (N := 2 * m) (a := 0) (u := [r, s])).mpr <| by
    have hr : 3 ≤ r ∧ r % 2 = 1 := ⟨by simp only [r, oddIdx]; omega, by simp only [r, oddIdx]; omega⟩
    have hs : 3 ≤ s ∧ s % 2 = 1 := by
      have := oddIdx_revIdx hm i
      have hge := oddIdx_ge_three m (revIdx m i)
      have hodd : (oddIdx m (revIdx m i)) % 2 = 1 := by simp only [oddIdx]; omega
      rw [this] at hge hodd
      exact ⟨by omega, by omega⟩
    refine ⟨by simp only [listSum]; omega, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hr
    · exact hs⟩

/-- Brown's left-deconcatenation derivation `∂_r : U_{2m} → U_{2m - r}` (`BrownDecomp2012`, eq. (4.1),
commuting with `f_2`): sends `(a, r :: u') ↦ (a, u')` and every other basis word to `0`. -/
noncomputable def brownDeconc {m : ℕ} (r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) (hr_lt : r < 2 * m) :
    (uTotalWords (2 * m) → ℚ) →ₗ[ℚ] (uTotalWords (2 * m - r) → ℚ) where
  toFun F w :=
    if h : 2 * w.1.1 + listSum w.1.2 = 2 * m - r ∧ (∀ x ∈ w.1.2, 3 ≤ x ∧ x % 2 = 1) then
      F ⟨(w.1.1, r :: w.1.2), (mem_uTotalWords_iff (N := 2 * m)).mpr <| by
        have hlen : listSum (r :: w.1.2) = r + listSum w.1.2 := rfl
        rw [hlen]
        refine ⟨by omega, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨hr3, hrodd⟩
        · exact h.2 x hx'⟩
    else 0
  map_add' F G := by
    ext w; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by
    ext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Brown's projected odd-coaction map `∂_O^φ : U_{2m} → ℚ^{m - 2}` sending
`F ↦ (c_{2m - r_j}(∂_{r_j} F))_{j : Fin (m - 2)}` (`r_j = 2j + 3`). -/
noncomputable def brownPartialO {m : ℕ} (_hm : 3 ≤ m) :
    (uTotalWords (2 * m) → ℚ) →ₗ[ℚ] (Fin (m - 2) → ℚ) where
  toFun F j :=
    let r := oddIdx m j
    have hr3 : 3 ≤ r := oddIdx_ge_three m j
    have hrm : r < 2 * m := oddIdx_lt _hm j
    have hrodd : r % 2 = 1 := by simp only [r, oddIdx]; omega
    let wSingle : uTotalWords (2 * m - r) :=
      ⟨(0, [2 * m - r]), (mem_uTotalWords_iff (N := 2 * m - r)).mpr <| by
        have hs : 3 ≤ 2 * m - r ∧ (2 * m - r) % 2 = 1 := by
          have := oddIdx_revIdx _hm j
          have hge := oddIdx_ge_three m (revIdx m j)
          have hodd : (oddIdx m (revIdx m j)) % 2 = 1 := by simp only [oddIdx]; omega
          rw [this] at hge hodd
          exact ⟨by omega, by omega⟩
        exact ⟨by simp [listSum], by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact hs⟩⟩
    brownDeconc r hr3 hrodd hrm F wSingle
  map_add' F G := by ext j; simp
  map_smul' c F := by ext j; simp

/-- **Machine-Checked Brown Full Derivation Kernel Theorem (Brown Lemma 4.2, eq. (4.3))**:
For every `m ≥ 3`, on the full word basis `uTotalWords (2 * m)` of `U_{2m} = ℚ⟨f_3, f_5, ...⟩ ⊗ ℚ[f_2]`,
the full truncation derivation `∂_{<2m} = (brownDeconc (oddIdx m j))_{j}` has exact
1-dimensional kernel `ℚ ∙ f_2^m`:
  `(∀ j w, brownDeconc (oddIdx m j) ... F w = 0) ↔ F ∈ Submodule.span ℚ {Pi.single (f2mWord hm) 1}`. -/
theorem ker_brownFullDeconc_eq_span_f2m {m : ℕ} (hm : 3 ≤ m) (F : uTotalWords (2 * m) → ℚ) :
    (∀ (j : Fin (m - 2)) (w : uTotalWords (2 * m - oddIdx m j)),
      brownDeconc (oddIdx m j) (oddIdx_ge_three m j) (by simp only [oddIdx]; omega)
        (oddIdx_lt hm j) F w = 0) ↔
      F ∈ Submodule.span ℚ {Pi.single (f2mWord (m := m)) (1 : ℚ)} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hzero
    have hval : ∀ v : uTotalWords (2 * m), v ≠ f2mWord (m := m) → F v = 0 := by
      rintro ⟨⟨a, u⟩, hv_mem⟩ hne
      have hv : 2 * a + listSum u = 2 * m ∧ ∀ x ∈ u, 3 ≤ x ∧ x % 2 = 1 :=
        (mem_uTotalWords_iff).mp hv_mem
      cases u with
      | nil =>
        exfalso; apply hne; apply Subtype.ext
        simp only [f2mWord, listSum] at hv ⊢
        exact Prod.ext (by omega) rfl
      | cons r u' =>
        have hr_mem := hv.2 r (List.mem_cons_self ..)
        have hsum_r : 2 * a + (r + listSum u') = 2 * m := hv.1
        have hr_le : r + 2 ≤ 2 * m := by
          cases u' with
          | nil =>
            simp only [listSum] at hsum_r
            omega
          | cons y ys =>
            have hy := hv.2 y (List.mem_cons_of_mem r (List.mem_cons_self ..))
            simp only [listSum] at hsum_r
            omega
        have hjlt : (r - 3) / 2 < m - 2 := by omega
        let j : Fin (m - 2) := ⟨(r - 3) / 2, hjlt⟩
        have hjr : oddIdx m j = r := by simp only [oddIdx, j]; omega
        have hcond : 2 * a + listSum u' = 2 * m - oddIdx m j ∧ ∀ x ∈ u', 3 ≤ x ∧ x % 2 = 1 :=
          ⟨by omega, fun y hy => hv.2 y (List.mem_cons_of_mem r hy)⟩
        have hmem_cons : (a, oddIdx m j :: u') ∈ uTotalWords (2 * m) :=
          (mem_uTotalWords_iff (N := 2 * m)).mpr <| by
            refine ⟨by change 2 * a + (oddIdx m j + listSum u') = 2 * m; omega, ?_⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact ⟨oddIdx_ge_three m j, by simp only [oddIdx]; omega⟩
            · exact hcond.2 x hx'
        have hspec := hzero j ⟨(a, u'), (mem_uTotalWords_iff (N := 2 * m - oddIdx m j)).mpr hcond⟩
        have hdeconc : brownDeconc (oddIdx m j) (oddIdx_ge_three m j) (by simp only [oddIdx]; omega)
            (oddIdx_lt hm j) F ⟨(a, u'), (mem_uTotalWords_iff (N := 2 * m - oddIdx m j)).mpr hcond⟩ =
            F ⟨(a, oddIdx m j :: u'), hmem_cons⟩ := by
          simp only [brownDeconc, LinearMap.coe_mk, AddHom.coe_mk]
          exact dite_eq_left_of_eq_true (eq_true hcond)
        rw [hdeconc] at hspec
        have hword_eq : (⟨(a, oddIdx m j :: u'), hmem_cons⟩ : uTotalWords (2 * m)) =
            ⟨(a, r :: u'), hv_mem⟩ := by
          apply Subtype.ext
          exact congrArg (fun z => (a, z :: u')) hjr
        rw [hword_eq] at hspec
        exact hspec
    refine ⟨F (f2mWord (m := m)), ?_⟩
    ext v
    by_cases hv : v = f2mWord (m := m)
    · subst hv; simp
    · simp [hv, hval v hv]
  · rintro ⟨c, rfl⟩ j ⟨⟨a, u⟩, hw⟩
    simp only [brownDeconc, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : 2 * a + listSum u = 2 * m - oddIdx m j := ((mem_uTotalWords_iff (N := 2 * m - oddIdx m j)).mp hw).1
    have h2 : ∀ x ∈ u, 3 ≤ x ∧ x % 2 = 1 := ((mem_uTotalWords_iff (N := 2 * m - oddIdx m j)).mp hw).2
    have hlt : oddIdx m j < 2 * m := oddIdx_lt hm j
    have hsum_c : 2 * a + (oddIdx m j + listSum u) = 2 * m := by omega
    have hmem_cons : (a, oddIdx m j :: u) ∈ uTotalWords (2 * m) :=
      (mem_uTotalWords_iff (N := 2 * m)).mpr <| by
        refine ⟨hsum_c, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨oddIdx_ge_three m j, by simp only [oddIdx]; omega⟩
        · exact h2 x hx'
    have hcond : 2 * a + listSum u = 2 * m - oddIdx m j ∧ ∀ x ∈ u, 3 ≤ x ∧ x % 2 = 1 := ⟨h1, h2⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hne : (⟨(a, oddIdx m j :: u), hmem_cons⟩ : uTotalWords (2 * m)) ≠ f2mWord (m := m) := by
      intro h
      have hl := congrArg (fun z : uTotalWords (2 * m) => z.1.2) h
      simp only [f2mWord] at hl
      exact List.cons_ne_nil _ _ hl
    simp [Pi.single_eq_of_ne hne]

/-- Evaluation formula for the projected map `brownPartialO`: it reads off the coefficient of the
length-2 odd-odd basis word `f_{r_j} f_{2m - r_j}` (`oddPairWord hm j`), showing explicitly why
`ker(brownPartialO)` on all of `U_{2m}` strictly contains `ℚ ∙ f_{2m}` for `m ≥ 4` (for example
`f_3 f_3 f_2` in weight `8`), whereas Brown's Lemma 4.2 kernel condition `ker(∂_{<2m}) = ℚ ∙ f_{2m}`
holds for the full truncation `∂_{<2m}` and restricts faithfully to `DZ_{2m}^m`. -/
theorem brownPartialO_apply {m : ℕ} (hm : 3 ≤ m) (F : uTotalWords (2 * m) → ℚ) (j : Fin (m - 2)) :
    brownPartialO hm F j = F (oddPairWord hm j) := by
  simp only [brownPartialO, LinearMap.coe_mk, AddHom.coe_mk, brownDeconc, oddPairWord]
  have hcond1 : 2 * (0 : ℕ) + listSum [2 * m - oddIdx m j] = 2 * m - oddIdx m j := by
    simp [listSum]
  have hcond2 : ∀ x ∈ [2 * m - oddIdx m j], 3 ≤ x ∧ x % 2 = 1 := by
    have := oddIdx_revIdx hm j
    have hge := oddIdx_ge_three m (revIdx m j)
    have hodd : (oddIdx m (revIdx m j)) % 2 = 1 := by simp only [oddIdx]; omega
    rw [this] at hge hodd
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact ⟨by omega, by omega⟩
  have hcond : 2 * (0 : ℕ) + listSum [2 * m - oddIdx m j] = 2 * m - oddIdx m j ∧
      ∀ x ∈ [2 * m - oddIdx m j], 3 ≤ x ∧ x % 2 = 1 := ⟨hcond1, hcond2⟩
  exact dite_eq_left_of_eq_true (eq_true hcond)

/-- Linear automorphism of `uTotalWords k → ℚ` rescaling the basis element `f_2^t f_{u_1} ⋯ f_{u_ℓ}`
by `(c t)⁻¹`, i.e. changing from the unrescaled word basis `{f_2^t ⊗ f_u}` to the Euler-normalized
basis `{b_t f_2^t ⊗ f_u}` where `ζ^m(2t) = b_t ζ^m(2)^t` (`c t ≠ 0`, `c 0 = 1`, e.g. `b_1 = 1`,
`b_2 = 2/5`). -/
noncomputable def rescaleEquiv (c : ℕ → ℚ) (hc : ∀ i, c i ≠ 0) (k : ℕ) :
    (uTotalWords k → ℚ) ≃ₗ[ℚ] (uTotalWords k → ℚ) where
  toFun v w := (c w.val.1)⁻¹ * v w
  invFun v w := c w.val.1 * v w
  map_add' v w := by ext; simp [mul_add]
  map_smul' s v := by ext; simp; ring
  left_inv v := by ext w; simp [← mul_assoc, mul_inv_cancel₀ (hc w.val.1)]
  right_inv v := by ext w; simp [← mul_assoc, inv_mul_cancel₀ (hc w.val.1)]

/-- Under `rescaleEquiv c hc`, Brown's normalized even word `b_t f_2^t` maps to unit coordinate `1`
at `(t, [])` for every `t ≥ 1`. -/
theorem rescaleEquiv_even_word (c : ℕ → ℚ) (hc : ∀ i, c i ≠ 0) {t : ℕ} (_ht : 1 ≤ t) :
    let wEven : uTotalWords (2 * t) :=
      ⟨(t, []), (mem_uTotalWords_iff (N := 2 * t)).mpr ⟨by rfl, by simp⟩⟩
    rescaleEquiv c hc (2 * t) (c t • Pi.single wEven (1 : ℚ)) =
      Pi.single wEven (1 : ℚ) := by
  intro wEven
  ext w
  by_cases h : w = wEven
  · subst h
    simp only [rescaleEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, wEven]
    exact inv_mul_cancel₀ (hc t)
  · simp [rescaleEquiv, h]

/-- Under `rescaleEquiv c hc` with `c 0 = 1`, every odd single-zeta word `f_{2n + 1}` is unchanged. -/
theorem rescaleEquiv_odd_word (c : ℕ → ℚ) (hc : ∀ i, c i ≠ 0) (hc0 : c 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    let wOdd : uTotalWords (2 * n + 1) :=
      ⟨(0, [2 * n + 1]), (mem_uTotalWords_iff (N := 2 * n + 1)).mpr ⟨by simp [listSum], by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; omega⟩⟩
    rescaleEquiv c hc (2 * n + 1) (Pi.single wOdd (1 : ℚ)) =
      Pi.single wOdd (1 : ℚ) := by
  intro wOdd
  ext w
  by_cases h : w = wOdd
  · subst h
    simp [rescaleEquiv, wOdd, hc0]
  · simp [rescaleEquiv, h]

/-- Left-deconcatenation `∂_r` preserves the `f_2`-exponent `t`, so `rescaleEquiv c hc` commutes
with every odd deconcatenation derivation `∂_r`. -/
theorem rescaleEquiv_intertwines (c : ℕ → ℚ) (hc : ∀ i, c i ≠ 0) {m r : ℕ} (h3 : 3 ≤ r)
    (ho : r % 2 = 1) (hlt : r < 2 * m) (v : uTotalWords (2 * m) → ℚ) :
    brownDeconc r h3 ho hlt (rescaleEquiv c hc (2 * m) v) =
      rescaleEquiv c hc (2 * m - r) (brownDeconc r h3 ho hlt v) := by
  ext w
  simp only [rescaleEquiv, brownDeconc, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk]
  split <;> simp

/-! ### Exact `(0)`-Shuffle Recurrence `u * J_u + (r - u) * J_{u-1} = 0` and Word-Level Cut Formulas -/

/-- **Exact Solution of the `(0)`-Shuffle Recurrence** (Brown's `I1`/`R1`–`R2` and eq. (4.10)–(4.11)):
For every integer `r ≥ 3`, if `J : ℕ → ℚ` satisfies the base normalization `J 0 = -1` (from
`I^L(0; 1, 0^{r-1}; 1) = -ζ^L(r)` and `c_r^φ(ζ^L(r)) = 1`) together with the `(0)`-shuffle recurrence
  `u * J u + (r - u) * J (u - 1) = 0`   for all `1 ≤ u ≤ r - 1`,
then `J u = -((-1)^u * C(r - 1, u))` for **ALL** `0 ≤ u ≤ r - 1`. -/
theorem J_formula_of_recurrence {r : ℕ} (_hr : 3 ≤ r) (J : ℕ → ℚ)
    (hJ0 : J 0 = -1)
    (hrec : ∀ u : ℕ, 1 ≤ u → u ≤ r - 1 →
      (u : ℚ) * J u + ((r - u : ℕ) : ℚ) * J (u - 1) = 0) :
    ∀ u : ℕ, u ≤ r - 1 → J u = -((-1 : ℚ) ^ u * (Nat.choose (r - 1) u : ℚ)) := by
  intro u
  induction u with
  | zero =>
    intro _
    rw [hJ0, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  | succ u ih =>
    intro hu
    have hstep := hrec (u + 1) (by omega) hu
    have hih : J u = -((-1 : ℚ) ^ u * (Nat.choose (r - 1) u : ℚ)) := ih (by omega)
    have hsub_eq : r - (u + 1) = r - 1 - u := by omega
    rw [hsub_eq] at hstep
    have habs : Nat.choose (r - 1) (u + 1) * (u + 1) = Nat.choose (r - 1) u * (r - 1 - u) :=
      Nat.choose_succ_right_eq (r - 1) u
    have habsQ : (Nat.choose (r - 1) (u + 1) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (Nat.choose (r - 1) u : ℚ) * ((r - 1 - u : ℕ) : ℚ) := by
      exact_mod_cast habs
    have hpow : (-1 : ℚ) ^ (u + 1) = -((-1 : ℚ) ^ u) := by rw [pow_succ]; ring
    have hkey : ((u + 1 : ℕ) : ℚ) * J (u + 1) =
        ((u + 1 : ℕ) : ℚ) * -((-1 : ℚ) ^ (u + 1) * (Nat.choose (r - 1) (u + 1) : ℚ)) := by
      have h1 : ((u + 1 : ℕ) : ℚ) * J (u + 1) =
          -((r - 1 - u : ℕ) : ℚ) * J u := by
        have hstep' : ((u + 1 : ℕ) : ℚ) * J (u + 1) + ((r - 1 - u : ℕ) : ℚ) * J u = 0 := by
          simpa [Nat.add_sub_cancel] using hstep
        have h2 : ((u + 1 : ℕ) : ℚ) * J (u + 1) =
            (u : ℚ) * J (u + 1) + J (u + 1) := by push_cast; ring
        linarith
      rw [h1, hih, hpow]
      calc
        -((r - 1 - u : ℕ) : ℚ) * -((-1 : ℚ) ^ u * (Nat.choose (r - 1) u : ℚ))
          = ((-1 : ℚ) ^ u) * ((Nat.choose (r - 1) u : ℚ) * ((r - 1 - u : ℕ) : ℚ)) := by ring
        _ = ((-1 : ℚ) ^ u) * ((Nat.choose (r - 1) (u + 1) : ℚ) * ((u + 1 : ℕ) : ℚ)) := by rw [← habsQ]
        _ = ((u + 1 : ℕ) : ℚ) * -(-(-1 : ℚ) ^ u * (Nat.choose (r - 1) (u + 1) : ℚ)) := by ring
    have hne : ((u + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hne hkey

/-- General word-level left-factor evaluator `c_r^φ(I^L(x0; mid; x1))` for `x0, x1 : Bool` and
`mid : List Bool`:
- vanishes if `x0 = x1` or `mid` does not contain a unique `true`;
- applies path reversal `I2` (`(-1)^r`) when `x0 = true`;
- evaluates `(0^u, 1, 0^{r - 1 - u})` (`0 ≤ u ≤ r - 1`) to `-(-1)^u C(r - 1, u)`. -/
def leftFactorEval (r : ℕ) (x0 x1 : Bool) (mid : List Bool) : ℤ :=
  if x0 = x1 then 0
  else
    let mid' : List Bool := if x0 then mid.reverse else mid
    let u := mid'.findIdx id
    if u < r ∧ mid'.count true = 1 then
      let signI2 : ℤ := if x0 then (-1 : ℤ) ^ r else 1
      0 - signI2 * ((-1 : ℤ) ^ u * (Nat.choose (r - 1) u : ℤ))
    else 0

lemma leftFactorVal_eq_eval (a b r p : ℕ) :
    leftFactorVal a b r p =
      leftFactorEval r (zetaLetter a b p) (zetaLetter a b (p + r + 1))
        ((List.range r).map (fun t => zetaLetter a b (p + 1 + t))) := by
  rfl

/-- Complete binary word representation of convergent descending double zeta values
`Z_a = ζ^m(2m - a, a) = I^m(0; 1, 0^{a-1}, 1, 0^{b-1}; 1)` for `a ≥ 1, b ≥ 1`. -/
def brownWord (a b : ℕ) : List Bool :=
  true :: List.replicate (a - 1) false ++ true :: List.replicate (b - 1) false

/-- Interior binary word of a single zeta value `I^m(0; 1, 0^{w-1}; 1) = -ζ^m(w)` (`w ≥ 1`). -/
def singleWord (w : ℕ) : List Bool :=
  true :: List.replicate (w - 1) false

lemma singleWord_length {w : ℕ} (hw : 1 ≤ w) : (singleWord w).length = w := by
  simp only [singleWord, List.length_cons, List.length_replicate]; omega

lemma brownWord_length {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (brownWord a b).length = a + b := by
  simp only [brownWord, List.length_append, List.length_cons, List.length_replicate]; omega

/-- Letter accessor `wordLetter w k`: `false` at `k = 0`, `true` at `k = w.length + 1`,
and `w[k - 1]` for `1 ≤ k ≤ w.length`. -/
def wordLetter (w : List Bool) (k : ℕ) : Bool :=
  if k = 0 then false
  else if k = w.length + 1 then true
  else w.getD (k - 1) false

lemma wordLetter_eq_getD {w : List Bool} {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ w.length) :
    wordLetter w k = w.getD (k - 1) false := by
  simp only [wordLetter, show k ≠ 0 by omega, ↓reduceIte, show k ≠ w.length + 1 by omega]

/-- Interior slice `(a_{p+1}, ..., a_{p+r})` of a binary word `w` cut at `p`. -/
def wordSlice (w : List Bool) (r p : ℕ) : List Bool :=
  (List.range r).map (fun t => wordLetter w (p + 1 + t))

/-- Quotient interior word `(a_1, ..., a_p, a_{p+r+1}, ..., a_N)` of `w` cut at `p`. -/
def wordQuotInt (w : List Bool) (r p : ℕ) : List Bool :=
  (List.range p).map (fun t => wordLetter w (1 + t)) ++
    (List.range (w.length - (p + r))).map (fun t => wordLetter w (p + r + 1 + t))

lemma wordQuotInt_length {w : List Bool} {r p : ℕ} (hr : r < w.length) (hp : p ≤ w.length - r) :
    (wordQuotInt w r p).length = w.length - r := by
  simp only [wordQuotInt, List.length_append, List.length_map, List.length_range]; omega

/-- Exact letter accessor for `singleWord N` (`N ≥ 1`): `0` at `k = 0`, `1` at `k = 1` and
`k = N + 1`, and `0` for `2 ≤ k ≤ N`. -/
lemma getElem?_replicate_false (n idx : ℕ) :
    (List.replicate n false)[idx]? = if idx < n then some false else none := by
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simp [h])]; simp
  · rw [List.getElem?_eq_none (by simp; omega)]

lemma wordLetter_singleWord {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N + 1) :
    wordLetter (singleWord N) k =
      if k = 0 then false else if k = N + 1 then true else decide (k = 1) := by
  unfold wordLetter
  rw [singleWord_length hN]
  split_ifs with h0 hN1
  · rfl
  · rfl
  · rw [List.getD_eq_getElem?_getD, singleWord]
    cases hk' : k - 1 with
    | zero =>
      have hk1 : k = 1 := by omega
      simp [hk1]
    | succ idx =>
      rw [List.getElem?_cons_succ, getElem?_replicate_false]
      have hne1 : k ≠ 1 := by omega
      split_ifs <;> simp [hne1]

/-- Exact shuffle-insertion coefficient of `v` in `(0) ∐ w` (sum over all insertion positions
`i ≤ w.length` of `0` into `w`, keeping endpoints fixed). -/
def shuffleZeroCoef (w v : List Bool) : ℕ :=
  ((Finset.range (w.length + 1)).filter fun i => w.insertIdx i false = v).card

/-- Helper: `List.insertIdx i false w = w.take i ++ false :: w.drop i` for `i ≤ w.length`. -/
lemma insertIdx_eq_take_drop (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    w.insertIdx i false = w.take i ++ false :: w.drop i := by
  induction w generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih i (by simp at hi; omega)

/-- Helper: `List.take` and `List.drop` on `List.replicate a false`. -/
lemma take_replicate_false (a i : ℕ) (hi : i ≤ a) :
    (List.replicate a false).take i = List.replicate i false := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 _; simp

lemma take_replicate_false_of_le (a i : ℕ) (hi : a ≤ i) :
    (List.replicate a false).take i = List.replicate a false := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 _; simp

lemma drop_replicate_false (a i : ℕ) :
    (List.replicate a false).drop i = List.replicate (a - i) false := by
  apply List.ext_getElem
  · simp
  · intro idx h1 _; simp

/-- Helper: `List.insertIdx` on `(0^a)` inserting `false` always yields `(0^{a + 1})`. -/
lemma insertIdx_false_replicate (a t : ℕ) (ht : t ≤ a) :
    (List.replicate a false).insertIdx t false = List.replicate (a + 1) false := by
  rw [insertIdx_eq_take_drop _ t (by simp [ht]), take_replicate_false a t ht, drop_replicate_false a t]
  have hcons : false :: List.replicate (a - t) false = List.replicate (a - t + 1) false := rfl
  rw [hcons, ← List.replicate_add]
  congr 1; omega

/-- Helper for `List.insertIdx` on the split word `(0^{u - 1}, 1, 0^v)` (`1 ≤ u`, any `v : ℕ`):
inserting `false` at any position `i ≤ (u - 1) + 1 + v` produces exactly
- `vL = (0^u, 1, 0^v)` when `i ≤ u - 1` (`u` positions),
- `vR = (0^{u - 1}, 1, 0^{v + 1})` when `u ≤ i ≤ u + v` (`v + 1` positions). -/
lemma shuffleZero_exact_words {u v : ℕ} (hu : 1 ≤ u) :
    let w := List.replicate (u - 1) false ++ true :: List.replicate v false
    let vL := List.replicate u false ++ true :: List.replicate v false
    let vR := List.replicate (u - 1) false ++ true :: List.replicate (v + 1) false
    shuffleZeroCoef w vL = u ∧
    shuffleZeroCoef w vR = v + 1 ∧
    ∀ target : List Bool, target ≠ vL → target ≠ vR → shuffleZeroCoef w target = 0 := by
  intro w vL vR
  have hlen_w : w.length = u + v := by
    simp only [w, List.length_append, List.length_replicate, List.length_cons]; omega
  have hinsL : ∀ i ≤ u - 1, w.insertIdx i false = vL := by
    intro i hi
    rw [insertIdx_eq_take_drop w i (by omega)]
    have hle : i ≤ (List.replicate (u - 1) false).length := by simp; omega
    rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
      ← List.cons_append, take_replicate_false (u - 1) i (by omega), drop_replicate_false]
    have hcons : false :: List.replicate (u - 1 - i) false = List.replicate (u - 1 - i + 1) false := rfl
    rw [hcons, ← List.append_assoc, ← List.replicate_add]
    have hu1 : i + (u - 1 - i + 1) = u := by omega
    rw [hu1]
  have hinsR : ∀ i, u ≤ i → i ≤ u + v → w.insertIdx i false = vR := by
    intro i hui hle
    rw [insertIdx_eq_take_drop w i (by omega)]
    have hlen1 : (List.replicate (u - 1) false).length = u - 1 := List.length_replicate
    rw [List.take_append, List.drop_append, hlen1,
      take_replicate_false_of_le (u - 1) i (by omega), drop_replicate_false]
    have hdrop_0 : List.replicate (u - 1 - i) false = [] := by
      rw [Nat.sub_eq_zero_of_le (by omega)]; rfl
    rw [hdrop_0, List.nil_append]
    have hlt1 : i - (u - 1) = i - u + 1 := by omega
    rw [hlt1]
    simp only [List.append_assoc]
    refine congrArg (List.replicate (u - 1) false ++ ·) ?_
    have hcons : (true :: List.replicate v false).take (i - u + 1) ++
        false :: (true :: List.replicate v false).drop (i - u + 1) =
        (true :: List.replicate v false).insertIdx (i - u + 1) false :=
      (insertIdx_eq_take_drop _ _ (by simp; omega)).symm
    rw [hcons, List.insertIdx_succ_cons]
    refine congrArg (true :: ·) ?_
    exact insertIdx_false_replicate v (i - u) (by omega)
  have hvL_ne_vR : vL ≠ vR := by
    intro heq
    have hidx := congrArg (fun l : List Bool => l.findIdx id) heq
    simp only [vL, vR, findIdx_replicate_false_true_replicate_false] at hidx
    omega
  have hfiltL : ((Finset.range (w.length + 1)).filter fun i => w.insertIdx i false = vL) =
      Finset.range (u - 1 + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hlen_w, w]
    constructor
    · rintro ⟨hlt, heq⟩
      by_contra hgt
      exact hvL_ne_vR (heq.symm.trans (hinsR i (by omega) (by omega)))
    · intro hlt
      exact ⟨by omega, hinsL i (by omega)⟩
  have hfiltR : ((Finset.range (w.length + 1)).filter fun i => w.insertIdx i false = vR) =
      Finset.Ico u (u + v + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hlen_w, w]
    constructor
    · rintro ⟨hlt, heq⟩
      by_contra hlt_u
      have hle : i ≤ u - 1 := by omega
      exact hvL_ne_vR ((hinsL i hle).symm.trans heq)
    · rintro ⟨hui, hlt⟩
      exact ⟨by omega, hinsR i hui (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold shuffleZeroCoef
    rw [hfiltL, Finset.card_range]; omega
  · unfold shuffleZeroCoef
    rw [hfiltR, Nat.card_Ico]; omega
  · intro target hneL hneR
    unfold shuffleZeroCoef
    have hemp : ((Finset.range (w.length + 1)).filter fun i => w.insertIdx i false = target) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hlt heq
      by_cases hui : i < u
      · exact hneL (heq.symm.trans (hinsL i (by omega)))
      · exact hneR (heq.symm.trans (hinsR i (by omega) (by omega)))
    rw [hemp, Finset.card_empty]

/-- Exact `(0)`-shuffle recurrence statement on words `(0^{u-1}, 1, 0^{r - 1 - u})`
(`1 ≤ u ≤ r - 1`): in `(0) ∐ (0^{u - 1}, 1, 0^{r - 1 - u})`, the word `(0^u, 1, 0^{r - 1 - u})`
appears with multiplicity `u`, `(0^{u - 1}, 1, 0^{r - u})` appears with multiplicity `r - u`,
and all other words have multiplicity `0`. -/
theorem exact_zero_shuffle_recurrence {r u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ r - 1) :
    let w := List.replicate (u - 1) false ++ true :: List.replicate (r - 1 - u) false
    let vL := List.replicate u false ++ true :: List.replicate (r - 1 - u) false
    let vR := List.replicate (u - 1) false ++ true :: List.replicate (r - u) false
    shuffleZeroCoef w vL = u ∧
    shuffleZeroCoef w vR = r - u ∧
    ∀ target : List Bool, target ≠ vL → target ≠ vR → shuffleZeroCoef w target = 0 := by
  have hsub : r - 1 - u + 1 = r - u := by omega
  simpa only [hsub] using (shuffleZero_exact_words (v := r - 1 - u) hu1)

/-- Word-basis element `(n, [])` representing `f_2^n` in `U_{2n}` for `n ≥ 1`. -/
def f2nWord {n : ℕ} (_hn : 1 ≤ n) : uTotalWords (2 * n) :=
  ⟨(n, []), (mem_uTotalWords_iff (N := 2 * n) (a := n) (u := [])).mpr ⟨by simp [listSum], by simp⟩⟩

/-- Word-basis element `(0, [2n + 1])` representing `f_{2n + 1}` in `U_{2n + 1}` for `n ≥ 1`. -/
def f2n1Word {n : ℕ} (hn : 1 ≤ n) : uTotalWords (2 * n + 1) :=
  ⟨(0, [2 * n + 1]), (mem_uTotalWords_iff (N := 2 * n + 1) (a := 0) (u := [2 * n + 1])).mpr <| by
    refine ⟨by simp [listSum], ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; omega⟩

/-- At weight `4` (`m = 2`), Brown's word basis `uTotalWords 4` consists solely of `f_2^2`,
so `(uTotalWords 4).card = 1`. -/
theorem uTotalWords_four_card : (uTotalWords 4).card = 1 := by
  have heq : uTotalWords 4 = {(2, [])} := by
    ext ⟨a, u⟩
    simp only [mem_uTotalWords_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hsum, hodd⟩
      cases u with
      | nil => simp only [listSum] at hsum; exact ⟨by omega, rfl⟩
      | cons x xs =>
        have hx := hodd x (List.mem_cons_self ..)
        cases xs with
        | nil => simp only [listSum] at hsum; omega
        | cons y ys =>
          have hy := hodd y (List.mem_cons_of_mem x (List.mem_cons_self ..))
          simp only [listSum] at hsum; omega
    · rintro ⟨rfl, rfl⟩
      simp [listSum]
  rw [heq, Finset.card_singleton]

/-- Evaluation of `D_r(I^m(0; 1, 0^{a-1}, 1, 0^{b-1}; 1))` on the convergent `a = 1` generator
`Z_1 = ζ^m(2m - 1, 1)` (`m ≥ 3`, odd `3 ≤ r ≤ 2m - 3`):
only the `p = 1` cut is nonzero (with `u = r - 1`), giving `leftFactorVal 1 (2m - 1) r 1 = +1`,
quotient `singleWord (2m - r)` (`-ζ^m(2m - r)`), and net `brownCutTerm 1 (2m - 1) r 1 = -1`. -/
theorem brownCutTerm_one_index {b r : ℕ} (hb : 3 ≤ b) (hr_lo : 3 ≤ r) (hrodd : Odd r)
    (hr_hi : r ≤ b - 2) :
    brownDR 1 b r = -1 ∧
    ∀ p ∈ Finset.range (1 + b - r + 1),
      brownCutTerm 1 b r p = if p = 1 then -1 else 0 := by
  have hcut : ∀ p ∈ Finset.range (1 + b - r + 1),
      brownCutTerm 1 b r p = if p = 1 then -1 else 0 := by
    intro p hp
    simp only [Finset.mem_range] at hp
    by_cases hp0 : p = 0
    · subst hp0
      have hnq : ¬ quotAdmissible 1 b r 0 := by
        rintro (h | h)
        · omega
        · rw [zetaLetter_after (a := 1) (b := b) (k := r + 1) (by omega) (by omega)] at h
          exact Bool.false_ne_true h
      simp [brownCutTerm, hnq]
    · by_cases hp1 : p = 1
      · subst hp1
        have hq : quotAdmissible 1 b r 1 := Or.inl le_rfl
        simp only [brownCutTerm, hq, ↓reduceIte]
        have hx0 : zetaLetter 1 b 1 = true := zetaLetter_at_one
        have hx1 : zetaLetter 1 b (1 + r + 1) = false :=
          zetaLetter_after (a := 1) (b := b) (by omega) (by omega)
        have hmid : (List.range r).map (fun t => zetaLetter 1 b (1 + 1 + t)) =
            true :: List.replicate (r - 1) false := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 _
            have hidx : idx < r := by simp at h1; exact h1
            simp only [List.getElem_map, List.getElem_range]
            cases idx with
            | zero => simp [zetaLetter]
            | succ k =>
              have hget : (true :: List.replicate (r - 1) false)[k + 1]'(by simp; omega) = false :=
                getElem_true_cons_replicate (by omega) (by omega)
              rw [hget]
              exact zetaLetter_after (a := 1) (b := b) (by omega) (by omega)
        have hrev : (true :: List.replicate (r - 1) false).reverse =
            List.replicate (r - 1) false ++ true :: List.replicate 0 false := by
          rw [List.reverse_cons, List.reverse_replicate]
          simp [List.replicate_zero]
        unfold leftFactorVal
        dsimp only
        have hfeq : ¬ (zetaLetter 1 b 1 = zetaLetter 1 b (1 + r + 1)) := by rw [hx0, hx1]; decide
        rw [ite_eq_right_iff.mpr (fun h => absurd h hfeq), hmid, hx0,
          ite_eq_left_iff.mpr (fun h => absurd rfl h), hrev,
          findIdx_replicate_false_true_replicate_false]
        have hlen : r - 1 < r := by omega
        have hcnt := count_true_replicate_false_true_replicate_false (r - 1) 0
        simp only [hlen, hcnt, and_self, ↓reduceIte]
        have hr1 : (-1 : ℤ) ^ r = -1 := hrodd.neg_one_pow
        have hev : (-1 : ℤ) ^ (r - 1) = 1 := by
          rcases hrodd with ⟨k, hk⟩
          have : r - 1 = 2 * k := by omega
          rw [this, pow_mul]; norm_num
        have hch : (r - 1).choose (r - 1) = 1 := Nat.choose_self (r - 1)
        rw [hr1, hev, hch]; ring
      · simp only [hp1, ↓reduceIte, brownCutTerm]
        have hq : quotAdmissible 1 b r p := Or.inl (by omega)
        rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
        have hlf : leftFactorVal 1 b r p = 0 := by
          unfold leftFactorVal
          dsimp only
          have hmid : (List.range r).map (fun t => zetaLetter 1 b (p + 1 + t)) =
              List.replicate r false := by
            apply map_range_all_false
            intro t ht
            exact zetaLetter_after (a := 1) (b := b) (by omega) (by omega)
          rw [hmid]
          by_cases heq : zetaLetter 1 b p = zetaLetter 1 b (p + r + 1)
          · simp [heq]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
            cases hxp : zetaLetter 1 b p with
            | true =>
              simp only [replicate_false_reverse, findIdx_replicate_false_eq_length,
                count_true_replicate_false_eq_zero, lt_irrefl, false_and, ↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, findIdx_replicate_false_eq_length,
                count_true_replicate_false_eq_zero, lt_irrefl, false_and]
        rw [hlf, neg_zero]
  refine ⟨?_, hcut⟩
  unfold brownDR
  rw [Finset.sum_congr rfl hcut, Finset.sum_ite_eq']
  have hmem : (1 : ℕ) ∈ Finset.range (1 + b - r + 1) := by
    simp only [Finset.mem_range]; omega
  simp [hmem]

/-- At weight `k = 4` (`m = 2`), Brown's `D_3` vanishes on BOTH convergent double zeta generators
`Z_1 = ζ^m(3, 1)` (`a = 1, b = 3`) and `Z_2 = ζ^m(2, 2)` (`a = 2, b = 2`). -/
theorem brownCutTerm_weight4_zero {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hab : a + b = 4) :
    brownDR a b 3 = 0 := by
  unfold brownDR
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_range] at hp
  have hlf : leftFactorVal a b 3 p = 0 := by
    unfold leftFactorVal
    dsimp only
    by_cases h1 : a = 1
    · subst h1
      have hp1 : p = 0 ∨ p = 1 := by omega
      rcases hp1 with rfl | rfl
      · have hx0 : zetaLetter 1 b 0 = false := zetaLetter_lt_one
        have hx1 : zetaLetter 1 b (0 + 3 + 1) = false := by
          change decide (4 = 1 ∨ 4 = 1 + 1 ∨ 4 = 1 + b + 1) = false
          have hne : 4 ≠ 1 + b + 1 := by omega
          simp [hne]
        rw [hx0, hx1]; simp
      · have hx0 : zetaLetter 1 b 1 = true := zetaLetter_at_one
        have hx1 : zetaLetter 1 b (1 + 3 + 1) = true := by
          have h5 : 1 + 3 + 1 = 1 + b + 1 := by omega
          rw [h5]; simp [zetaLetter]
        rw [hx0, hx1]; simp
    · have ha2_eq : a = 2 := by omega
      have hb2_eq : b = 2 := by omega
      subst ha2_eq; subst hb2_eq
      have hp1 : p = 0 ∨ p = 1 := by omega
      rcases hp1 with rfl | rfl
      · have hx0 : zetaLetter 2 2 0 = false := zetaLetter_lt_one
        have hx1 : zetaLetter 2 2 (0 + 3 + 1) = false := by
          change decide (4 = 1 ∨ 4 = 2 + 1 ∨ 4 = 2 + 2 + 1) = false
          simp
        rw [hx0, hx1]; simp
      · have hx0 : zetaLetter 2 2 1 = true := zetaLetter_at_one
        have hx1 : zetaLetter 2 2 (1 + 3 + 1) = true := by
          have h5 : 1 + 3 + 1 = 2 + 2 + 1 := by omega
          rw [h5]; simp [zetaLetter]
        rw [hx0, hx1]; simp
  simp [brownCutTerm, hlf]

/-- On a single odd zeta word `singleWord N` (`N ≥ 4` even, odd `3 ≤ r ≤ N - 2`), Brown's cut sum
vanishes identically (`D_r(ζ^m(N)) = 0`). -/
theorem brownCutTerm_singleWord_zero {N r : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    (hr_lo : 3 ≤ r) (hrodd : Odd r) (hr_hi : r ≤ N - 2) :
    ∀ p ∈ Finset.range (N - r + 1),
      (0 : ℤ) - leftFactorEval r (wordLetter (singleWord N) p)
        (wordLetter (singleWord N) (p + r + 1)) (wordSlice (singleWord N) r p) = 0 := by
  intro p hp
  simp only [Finset.mem_range] at hp
  rw [wordLetter_singleWord (by omega) (by omega), wordLetter_singleWord (by omega) (by omega)]
  have hlf : leftFactorEval r
      (if p = 0 then false else if p = N + 1 then true else decide (p = 1))
      (if p + r + 1 = 0 then false else if p + r + 1 = N + 1 then true else decide (p + r + 1 = 1))
      (wordSlice (singleWord N) r p) = 0 := by
    by_cases hp1 : p = 1
    · subst hp1
      have hx0 : (if 1 = 0 then false else if 1 = N + 1 then true else decide (1 = 1)) = true := by
        simp
      have hx1 : (if 1 + r + 1 = 0 then false else if 1 + r + 1 = N + 1 then true else decide (1 + r + 1 = 1)) = false := by
        have hne : 1 + r ≠ N := by rcases hNeven with ⟨k, rfl⟩; rcases hrodd with ⟨j, rfl⟩; omega
        simp [hne]
      have hmid : wordSlice (singleWord N) r 1 = List.replicate r false := by
        apply map_range_all_false
        intro t ht
        rw [wordLetter_singleWord (by omega) (by omega)]
        have hne1 : 1 + 1 + t ≠ 1 := by omega
        have hneN : 1 + 1 + t ≠ N + 1 := by
          rcases hNeven with ⟨k, rfl⟩; rcases hrodd with ⟨j, rfl⟩; omega
        simp [hne1, hneN]
      rw [hx0, hx1, hmid]
      unfold leftFactorEval
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => by cases h), ite_eq_left_iff.mpr (fun h => absurd rfl h),
        replicate_false_reverse, findIdx_replicate_false_eq_length]
      simp [count_true_replicate_false_eq_zero]
    · have hx0 : (if p = 0 then false else if p = N + 1 then true else decide (p = 1)) = false := by
        have h2 : p ≠ N + 1 := by omega
        simp [hp1, h2]
      rw [hx0]
      have hplast_imp : (if p + r + 1 = 0 then false else if p + r + 1 = N + 1 then true else decide (p + r + 1 = 1)) = true →
          p = N - r := by
        intro hx1
        by_cases h0 : p + r + 1 = 0
        · omega
        · by_cases hN : p + r + 1 = N + 1
          · omega
          · exfalso; simp at hx1; omega
      cases x1 : (if p + r + 1 = 0 then false else if p + r + 1 = N + 1 then true else decide (p + r + 1 = 1)) with
      | false =>
        unfold leftFactorEval
        dsimp only
        simp
      | true =>
        have hplast : p = N - r := hplast_imp x1
        unfold leftFactorEval
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmid : wordSlice (singleWord N) r p = List.replicate r false := by
          apply map_range_all_false
          intro t ht
          rw [wordLetter_singleWord (by omega) (by omega)]
          have hneN1 : p + 1 + t ≠ N + 1 := by omega
          have hne1 : p + 1 + t ≠ 1 := by omega
          simp [hneN1, hne1]
        rw [hmid, findIdx_replicate_false_eq_length]
        simp [count_true_replicate_false_eq_zero]
  rw [hlf]; simp

/-- Word-level cut term using `wordLetter`, `wordSlice`, and `leftFactorEval` directly,
matching Brown's Definition 4.4 verbatim on `brownWord a b`. -/
def brownCutTermWord (a b r p : ℕ) : ℤ :=
  0 - if quotAdmissible a b r p then
    leftFactorEval r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
      (wordSlice (brownWord a b) r p)
  else 0

lemma wordLetter_brownWord {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k ≤ a + b + 1) :
    wordLetter (brownWord a b) k = zetaLetter a b k := by
  unfold wordLetter zetaLetter
  simp only [brownWord_length ha hb]
  split_ifs with h0 hN1
  · subst h0; simp
  · subst hN1; simp
  · rw [List.getD_eq_getElem?_getD]
    unfold brownWord
    have hlen1 : (true :: List.replicate (a - 1) false).length = a := by simp; omega
    by_cases hlt_a : k - 1 < a
    · rw [List.getElem?_append_left (by omega)]
      cases hk' : k - 1 with
      | zero =>
        have hk1 : k = 1 := by omega
        simp [hk1]
      | succ idx =>
        rw [List.getElem?_cons_succ, getElem?_replicate_false]
        have hne : k ≠ 1 ∧ k ≠ a + 1 := by omega
        simp [show idx < a - 1 by omega, hne.1, hne.2, hN1]
    · rw [List.getElem?_append_right (by omega), hlen1]
      have hka : k = a + 1 ∨ a + 1 < k := by omega
      rcases hka with rfl | hgt
      · simp
      · have hsub : k - 1 - a = (k - a - 2) + 1 := by omega
        have hlt_b : k - a - 2 < b - 1 := by omega
        rw [hsub, List.getElem?_cons_succ, getElem?_replicate_false]
        simp [hlt_b, show k ≠ 1 by omega, show k ≠ a + 1 by omega, hN1]

lemma brownCutTermWord_eq_brownCutTerm {a b r p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpr : p + r ≤ a + b) :
    brownCutTermWord a b r p = brownCutTerm a b r p := by
  unfold brownCutTermWord brownCutTerm
  simp only [leftFactorVal_eq_eval, wordSlice,
    wordLetter_brownWord ha hb (by omega : p ≤ a + b + 1),
    wordLetter_brownWord ha hb (by omega : p + r + 1 ≤ a + b + 1)]
  have hmid : List.map (fun t => wordLetter (brownWord a b) (p + 1 + t)) (List.range r) =
      List.map (fun t => zetaLetter a b (p + 1 + t)) (List.range r) :=
    List.map_congr_left fun t ht => by
      simp only [List.mem_range] at ht
      exact wordLetter_brownWord ha hb (by omega)
  rw [hmid]
  split_ifs <;> simp

/-- Word-basis Deconcatenation/cut total sum for `brownWord a b` and cut weight `r`. -/
def brownDRWord (a b r : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (a + b - r + 1), brownCutTermWord a b r p

/-- Primitive left-factor evaluator parameterized solely by the sequence `J : ℕ → ℚ`
(solved uniquely from `J 0 = -1` and `u * J u + (r - u) * J (u - 1) = 0` in `J_formula_of_recurrence`). -/
def leftFactorOfJ (J : ℕ → ℚ) (r : ℕ) (x0 x1 : Bool) (mid : List Bool) : ℚ :=
  if x0 = x1 then 0
  else
    let mid' : List Bool := if x0 then mid.reverse else mid
    let u := mid'.findIdx id
    if u < r ∧ mid'.count true = 1 then
      let signI2 : ℚ := if x0 then (-1 : ℚ) ^ r else 1
      signI2 * J u
    else 0

/-- **Unique Evaluation of `leftFactorOfJ` from the `(0)`-Shuffle Recurrence**:
Whenever `J` satisfies `J 0 = -1` and `u * J u + (r - u) * J (u - 1) = 0` (`1 ≤ u ≤ r - 1`),
`leftFactorOfJ J r x0 x1 mid = (leftFactorEval r x0 x1 mid : ℚ)` for ALL `x0, x1, mid`. -/
theorem leftFactorOfJ_eq_leftFactorEval {r : ℕ} (hr : 3 ≤ r) (J : ℕ → ℚ)
    (hJ0 : J 0 = -1)
    (hrec : ∀ u : ℕ, 1 ≤ u → u ≤ r - 1 →
      (u : ℚ) * J u + ((r - u : ℕ) : ℚ) * J (u - 1) = 0)
    (x0 x1 : Bool) (mid : List Bool) :
    leftFactorOfJ J r x0 x1 mid = (leftFactorEval r x0 x1 mid : ℚ) := by
  have hJ := J_formula_of_recurrence hr J hJ0 hrec
  unfold leftFactorOfJ leftFactorEval
  dsimp only
  by_cases h1 : x0 = x1
  · simp [h1]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h1)]
    cases x0 with
    | true =>
      simp only [↓reduceIte]
      split_ifs with h3
      · have hu : List.findIdx id mid.reverse ≤ r - 1 := by omega
        rw [hJ _ hu]
        simp only [Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast]
        ring
      · rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h3
      · have hu : List.findIdx id mid ≤ r - 1 := by omega
        rw [hJ _ hu]
        simp only [Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast]
        ring
      · rfl

/-- Single-word projection functional for the right-hand factor in Brown's Def. 4.4:
sends `[]` to `0` (regularization `I1`/`R1`) and `(1, 0^{w - 1})` to `-ζ^m(w)` (`R0`), and projects out
`0`-leading words (`false :: _`). Note that general motivic iterated integrals starting with `0`
need **not** vanish (for instance `I^m(0; 0, 1, 0; 1) = 2 ζ^m(3) ≠ 0`); therefore the genuine
vector-valued Definition 4.4 bridge used in `BrownMotivicSystem` is
`brownDef44VectorCutSum_eq_brownDR_smul` below, which makes **zero** assumption about `0`-leading
or empty quotient words because every cut with nonzero left factor has interior quotient word
`singleWord (a + b - r)`. -/
def singleWordEval (w : List Bool) (f : ℕ → ℚ) : ℚ :=
  match w with
  | [] => 0
  | false :: _ => 0
  | true :: rest => -(f (rest.length + 1))

/-- Literal Brown Definition 4.4 cut term for `I^m(0; 1, 0^{a - 1}, 1, 0^{b - 1}; 1)` at cut `p`
and cut weight `r` using only the primitive `J`-sequence `leftFactorOfJ J` and `wordQuotInt`. -/
def brownDef44CutTerm (J : ℕ → ℚ) (f : ℕ → ℚ) (a b r p : ℕ) : ℚ :=
  leftFactorOfJ J r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
      (wordSlice (brownWord a b) r p) *
    singleWordEval (wordQuotInt (brownWord a b) r p) f

/-- **Exact Quotient Word Identification on Admissible Nonzero Cuts**:
For `a ≥ 1, b ≥ 1, 3 ≤ r < a + b, p ≤ a + b - r`:
1. If `quotAdmissible a b r p` and `leftFactorEval ≠ 0`, then `wordQuotInt (brownWord a b) r p = singleWord (a + b - r)`.
2. If `¬ quotAdmissible a b r 0`, then `wordQuotInt (brownWord a b) r 0` begins with `false`. -/
lemma wordQuotInt_eq_singleWord_of_admissible_nonzero {a b r p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr_lo : 3 ≤ r) (hr_hi : r < a + b) (hp : p ≤ a + b - r)
    (hne : leftFactorEval r (zetaLetter a b p) (zetaLetter a b (p + r + 1))
      ((List.range r).map (fun t => zetaLetter a b (p + 1 + t))) ≠ 0) :
    wordQuotInt (brownWord a b) r p = singleWord (a + b - r) := by
  have hmap_eq_single : ∀ (n : ℕ) (g : ℕ → Bool), 1 ≤ n → g 0 = true →
      (∀ t, t < n → t ≠ 0 → g t = false) →
      (List.range n).map g = singleWord n := by
    intro n g hn1 hg0 hg_rest
    apply List.ext_getElem
    · simp [singleWord_length hn1]
    · intro idx h1 _
      have hidx : idx < n := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_range]
      cases idx with
      | zero => rw [hg0]; simp [singleWord]
      | succ k => rw [hg_rest (k + 1) hidx (by omega)]; simp [singleWord]
  unfold wordQuotInt
  simp only [brownWord_length ha hb]
  have hmap1 : (List.range p).map (fun t => wordLetter (brownWord a b) (1 + t)) =
      (List.range p).map (fun t => zetaLetter a b (1 + t)) :=
    List.map_congr_left fun t ht => by simp only [List.mem_range] at ht; exact wordLetter_brownWord ha hb (by omega)
  have hmap2 : (List.range (a + b - (p + r))).map (fun t => wordLetter (brownWord a b) (p + r + 1 + t)) =
      (List.range (a + b - (p + r))).map (fun t => zetaLetter a b (p + r + 1 + t)) :=
    List.map_congr_left fun t ht => by simp only [List.mem_range] at ht; exact wordLetter_brownWord ha hb (by omega)
  rw [hmap1, hmap2]
  by_cases hp0 : p = 0
  · subst hp0
    simp only [List.range_zero, List.map_nil, List.nil_append, zero_add]
    unfold leftFactorEval at hne
    dsimp only at hne
    rw [zetaLetter_lt_one] at hne
    have har : a = r := by
      cases hx1 : zetaLetter a b (r + 1) with
      | false =>
        exfalso; apply hne; simp [hx1]
      | true =>
        unfold zetaLetter at hx1
        simp at hx1; omega
    refine hmap_eq_single (a + b - r) (fun t => zetaLetter a b (r + 1 + t)) (by omega) ?_ ?_
    · rw [show r + 1 + 0 = a + 1 by omega, zetaLetter_at_ap1]
    · intro t ht _
      exact zetaLetter_after (a := a) (b := b) (by omega) (by omega)
  · have hp1 : 1 ≤ p := by omega
    by_cases hap : a < p
    · exfalso
      apply hne
      unfold leftFactorEval
      dsimp only
      have hmid_all_false : (List.range r).map (fun t => zetaLetter a b (p + 1 + t)) =
          List.replicate r false :=
        map_range_all_false fun t ht =>
          zetaLetter_after (a := a) (b := b) (by omega) (by omega)
      rw [hmid_all_false]
      by_cases hfeq : zetaLetter a b p = zetaLetter a b (p + r + 1)
      · simp [hfeq]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hfeq)]
        cases hxp : zetaLetter a b p with
        | true =>
          simp [findIdx_replicate_false_eq_length,
            count_true_replicate_false_eq_zero]
        | false =>
          simp [findIdx_replicate_false_eq_length, count_true_replicate_false_eq_zero]
    · by_cases hpr : p + r ≤ a
      · exfalso
        apply hne
        unfold leftFactorEval
        dsimp only
        by_cases hp2 : 2 ≤ p
        · have hxp : zetaLetter a b p = false :=
            zetaLetter_between (a := a) (b := b) hp2 (by omega)
          by_cases hpreq : p + r = a
          · have hx1 : zetaLetter a b (p + r + 1) = true := by
              rw [show p + r + 1 = a + 1 by omega, zetaLetter_at_ap1]
            have hmid : (List.range r).map (fun t => zetaLetter a b (p + 1 + t)) =
                List.replicate r false :=
              map_range_all_false fun t ht =>
                zetaLetter_between (a := a) (b := b) (by omega) (by omega)
            simp [hxp, hx1, hmid, findIdx_replicate_false_eq_length,
              count_true_replicate_false_eq_zero]
          · have hxpr : zetaLetter a b (p + r + 1) = false :=
              zetaLetter_between (a := a) (b := b) (by omega) (by omega)
            simp [hxp, hxpr]
        · have hp_one : p = 1 := by omega
          rw [hp_one, zetaLetter_at_one]
          by_cases hreq : 1 + r = a
          · have hx1 : zetaLetter a b (1 + r + 1) = true := by
              rw [show 1 + r + 1 = a + 1 by omega, zetaLetter_at_ap1]
            simp [hx1]
          · have hx1 : zetaLetter a b (1 + r + 1) = false :=
              zetaLetter_between (a := a) (b := b) (by omega) (by omega)
            have hmid : (List.range r).map (fun t => zetaLetter a b (1 + 1 + t)) =
                List.replicate r false :=
              map_range_all_false fun t ht =>
                zetaLetter_between (a := a) (b := b) (by omega) (by omega)
            simp [hx1, hmid, findIdx_replicate_false_eq_length,
              count_true_replicate_false_eq_zero]
      · apply List.ext_getElem
        · simp only [singleWord, List.length_append, List.length_map, List.length_range,
            List.length_cons, List.length_replicate]; omega
        · intro idx h1 _
          have hidx_lt : idx < a + b - r := by
            simp only [List.length_append, List.length_map, List.length_range] at h1; omega
          simp only [singleWord]
          cases idx with
          | zero =>
            rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range, add_zero, List.getElem_cons_zero]
            exact zetaLetter_at_one
          | succ k =>
            have hfalse : ((List.range p).map (fun t => zetaLetter a b (1 + t)) ++
                (List.range (a + b - (p + r))).map (fun t => zetaLetter a b (p + r + 1 + t)))[k + 1]'h1 = false := by
              by_cases hkp : k + 1 < p
              · rw [List.getElem_append_left (by simp; omega)]
                simp only [List.getElem_map, List.getElem_range]
                exact zetaLetter_between (a := a) (b := b) (by omega) (by omega)
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
                exact zetaLetter_after (a := a) (b := b) (by omega) (by omega)
            rw [hfalse]
            simp

lemma wordQuotInt_head_false_of_not_admissible {a b r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr_hi : r < a + b) (hnq : ¬ quotAdmissible a b r 0) :
    ∃ rest : List Bool, wordQuotInt (brownWord a b) r 0 = false :: rest := by
  unfold wordQuotInt
  rw [brownWord_length ha hb]
  simp only [List.range_zero, List.map_nil, List.nil_append, zero_add]
  have hz : zetaLetter a b (r + 1) = false := by
    cases h : zetaLetter a b (r + 1) with
    | false => rfl
    | true => exact absurd (Or.inr h) hnq
  have hpos : 1 ≤ a + b - r := by omega
  have hsplit : List.range (a + b - r) = 0 :: (List.range (a + b - r - 1)).map (· + 1) := by
    have h1 : a + b - r = (a + b - r - 1) + 1 := by omega
    conv_lhs => rw [h1, List.range_succ_eq_map]
  rw [hsplit, List.map_cons, wordLetter_brownWord ha hb (by omega), Nat.add_zero, hz]
  refine ⟨(List.range (a + b - r - 1)).map (fun t => wordLetter (brownWord a b) (r + 1 + (t + 1))), ?_⟩
  refine congrArg (false :: ·) ?_
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => rfl

/-- Total literal Brown Definition 4.4 cut sum for `I^m(0; 1, 0^{a - 1}, 1, 0^{b - 1}; 1)` using only
the primitive `J`-sequence `leftFactorOfJ J` and the quotient word evaluator `singleWordEval`. -/
def brownDef44CutSum (J : ℕ → ℚ) (f : ℕ → ℚ) (a b r : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (a + b - r + 1), brownDef44CutTerm J f a b r p

/-- **Zero-Shortcut Derivation of the Coaction Matrix Action from Brown's Literal Cut Formula**:
From the `(0)`-shuffle recurrence (`J 0 = -1`, `u * J u + (r - u) * J (u - 1) = 0`) alone,
every cut term of Brown's literal Definition 4.4 sum `brownDef44CutSum J f a b r` collapses to
`(brownCutTerm a b r p : ℚ) * f (a + b - r)`, and hence
  `brownDef44CutSum J f a b r = (brownDR a b r : ℚ) * f (a + b - r)`. -/
theorem brownDef44CutSum_eq_brownDR_mul {a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr_lo : 3 ≤ r) (_hrodd : Odd r) (hr_hi : r ≤ a + b - 3)
    (J : ℕ → ℚ) (hJ0 : J 0 = -1)
    (hrec : ∀ u : ℕ, 1 ≤ u → u ≤ r - 1 → (u : ℚ) * J u + ((r - u : ℕ) : ℚ) * J (u - 1) = 0)
    (f : ℕ → ℚ) :
    brownDef44CutSum J f a b r = (brownDR a b r : ℚ) * f (a + b - r) := by
  unfold brownDef44CutSum brownDR
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  unfold brownDef44CutTerm
  have hlf : leftFactorOfJ J r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
      (wordSlice (brownWord a b) r p) =
      (leftFactorEval r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
        (wordSlice (brownWord a b) r p) : ℚ) :=
    leftFactorOfJ_eq_leftFactorEval hr_lo J hJ0 hrec _ _ _
  have hlf_bridge : leftFactorEval r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
      (wordSlice (brownWord a b) r p) =
      leftFactorEval r (zetaLetter a b p) (zetaLetter a b (p + r + 1))
        ((List.range r).map (fun t => zetaLetter a b (p + 1 + t))) := by
    rw [wordLetter_brownWord ha hb (by omega), wordLetter_brownWord ha hb (by omega)]
    unfold wordSlice
    exact congrArg (leftFactorEval r _ _) (List.map_congr_left fun t ht => by
      simp only [List.mem_range] at ht
      exact wordLetter_brownWord ha hb (by omega))
  rw [hlf]
  by_cases hq : quotAdmissible a b r p
  · by_cases hne : leftFactorEval r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
        (wordSlice (brownWord a b) r p) = 0
    · rw [hne, Int.cast_zero, zero_mul]
      have hcut0 : brownCutTerm a b r p = 0 := by
        unfold brownCutTerm
        rw [ite_eq_left_iff.mpr (fun h => absurd hq h), leftFactorVal_eq_eval, ← hlf_bridge, hne, neg_zero]
      rw [hcut0, Int.cast_zero, zero_mul]
    · have hne' : leftFactorEval r (zetaLetter a b p) (zetaLetter a b (p + r + 1))
          ((List.range r).map (fun t => zetaLetter a b (p + 1 + t))) ≠ 0 := by
        rwa [← hlf_bridge]
      rw [wordQuotInt_eq_singleWord_of_admissible_nonzero ha hb hr_lo (by omega) (by omega) hne']
      have hsw : singleWordEval (singleWord (a + b - r)) f = -f (a + b - r) := by
        change -(f ((List.replicate (a + b - r - 1) false).length + 1)) = -f (a + b - r)
        simp only [List.length_replicate]; congr 2; omega
      rw [hsw]
      have hcut_eq : (brownCutTerm a b r p : ℚ) =
          -(leftFactorEval r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
            (wordSlice (brownWord a b) r p) : ℚ) := by
        unfold brownCutTerm
        rw [ite_eq_left_iff.mpr (fun h => absurd hq h), leftFactorVal_eq_eval, ← hlf_bridge]
        push_cast; rfl
      rw [hcut_eq]; ring
  · have hp0 : p = 0 := by by_contra hne0; exact hq (Or.inl (by omega))
    subst hp0
    rcases wordQuotInt_head_false_of_not_admissible ha hb (by omega) hq with ⟨rest, hrest⟩
    rw [hrest]
    have hsw0 : singleWordEval (false :: rest) f = 0 := rfl
    rw [hsw0, mul_zero]
    have hcut0 : brownCutTerm a b r 0 = 0 := by
      unfold brownCutTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
    rw [hcut0, Int.cast_zero, zero_mul]

/-- Genuine vector-valued Brown Definition 4.4 cut term: left factor evaluated via
`leftFactorOfJ J`, tensored with an arbitrary vector-valued quotient integral `Q : List Bool → V`
on the exact interior quotient word `wordQuotInt (brownWord a b) r p`. -/
def brownDef44VectorCutTerm (J : ℕ → ℚ) (a b r p : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (Q : List Bool → V) : V :=
  leftFactorOfJ J r (wordLetter (brownWord a b) p) (wordLetter (brownWord a b) (p + r + 1))
      (wordSlice (brownWord a b) r p) •
    Q (wordQuotInt (brownWord a b) r p)

/-- Genuine vector-valued Brown Definition 4.4 cut sum on `I^m(0; 1, 0^{a - 1}, 1, 0^{b - 1}; 1)`. -/
def brownDef44VectorCutSum (J : ℕ → ℚ) (a b r : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (Q : List Bool → V) : V :=
  ∑ p ∈ Finset.range (a + b - r + 1), brownDef44VectorCutTerm J a b r p Q

/-- **Vector-Valued Definition 4.4 Cut Reduction (No Vanishing Assumption on `0`-Leading Words)**:
For ANY `ℚ`-vector space `V`, ANY quotient integral map `Q : List Bool → V`, and ANY `z : V` with
ONLY the single-zeta normalization `Q (singleWord (a + b - r)) = -z` (with NO assumption at all on
`Q []` or `Q (false :: _)`), the vector-valued Definition 4.4 cut sum equals `(brownDR a b r : ℚ) • z`.
Every cut whose left factor vanishes contributes `0` regardless of its quotient word, and every cut
whose left factor is nonzero has exact interior quotient word `singleWord (a + b - r)` by
`wordQuotInt_eq_singleWord_of_admissible_nonzero`. -/
theorem brownDef44VectorCutSum_eq_brownDR_smul {a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr_lo : 3 ≤ r) (_hrodd : Odd r) (hr_hi : r ≤ a + b - 3)
    (J : ℕ → ℚ) (hJ0 : J 0 = -1)
    (hrec : ∀ u : ℕ, 1 ≤ u → u ≤ r - 1 → (u : ℚ) * J u + ((r - u : ℕ) : ℚ) * J (u - 1) = 0)
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (Q : List Bool → V) (z : V) (hQ : Q (singleWord (a + b - r)) = -z) :
    brownDef44VectorCutSum J a b r Q = (brownDR a b r : ℚ) • z := by
  unfold brownDef44VectorCutSum brownDR
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  unfold brownDef44VectorCutTerm
  rw [leftFactorOfJ_eq_leftFactorEval hr_lo J hJ0 hrec]
  have hword : wordSlice (brownWord a b) r p =
      (List.range r).map (fun t => zetaLetter a b (p + 1 + t)) := by
    unfold wordSlice
    exact List.map_congr_left fun t ht => by
      simp only [List.mem_range] at ht
      exact wordLetter_brownWord ha hb (by omega)
  rw [hword, wordLetter_brownWord ha hb (show p ≤ a + b + 1 by omega),
    wordLetter_brownWord ha hb (show p + r + 1 ≤ a + b + 1 by omega)]
  by_cases h : leftFactorEval r (zetaLetter a b p) (zetaLetter a b (p + r + 1))
      ((List.range r).map (fun t => zetaLetter a b (p + 1 + t))) = 0
  · rw [h, Int.cast_zero, zero_smul]
    unfold brownCutTerm leftFactorVal
    have h0 : (if zetaLetter a b p = zetaLetter a b (p + r + 1) then (0 : ℤ)
        else
          let mid' := if zetaLetter a b p then
            List.reverse ((List.range r).map fun t => zetaLetter a b (p + 1 + t))
          else (List.range r).map fun t => zetaLetter a b (p + 1 + t)
          let u := mid'.findIdx id
          if u < r ∧ mid'.count true = 1 then
            0 - (if zetaLetter a b p then (-1 : ℤ) ^ r else 1) *
              ((-1 : ℤ) ^ u * ↑((r - 1).choose u))
          else 0) = 0 := by
      simpa [leftFactorEval] using h
    rw [h0]; simp
  · rw [wordQuotInt_eq_singleWord_of_admissible_nonzero ha hb hr_lo (by omega) (by omega) h, hQ]
    have hcut : brownCutTerm a b r p = -leftFactorEval r (zetaLetter a b p) (zetaLetter a b (p + r + 1))
        ((List.range r).map (fun t => zetaLetter a b (p + 1 + t))) := by
      unfold brownCutTerm
      by_cases hq : quotAdmissible a b r p
      · simp [hq, leftFactorVal_eq_eval]
      · exfalso
        have hp0 : p = 0 := by by_contra hne0; exact hq (Or.inl (by omega))
        subst hp0
        unfold leftFactorEval at h
        dsimp only at h
        rw [zetaLetter_lt_one, zero_add] at h
        cases hx1 : zetaLetter a b (r + 1) with
        | false => rw [hx1] at h; exact h (by simp)
        | true => exact hq (Or.inr hx1)
    rw [hcut, smul_neg, ← neg_smul]; push_cast; rfl

/-- The wrong-weight word `(0, [2m - 3, 3, 3])` has weight `2m + 3` and does not belong to
`uTotalWords (2 * m)`. -/
theorem wrong_weight_word_not_mem {m : ℕ} (hm : 4 ≤ m) :
    (0, [2 * m - 3, 3, 3]) ∉ uTotalWords (2 * m) := by
  intro h
  have hw := (mem_uTotalWords_iff.mp h).1
  simp only [listSum] at hw
  omega

/-- Corrected weight-`2m` depth-`2` witness `w_m = (m - 3, [3, 3]) ∈ uTotalWords (2 * m)`
(representing `f_2^{m - 3} f_3 f_3`, or `b_{m - 3} f_2^{m - 3} f_3 f_3` in the unrescaled basis)
for every `m ≥ 4`. -/
noncomputable def depthTwoWitness {m : ℕ} (hm : 4 ≤ m) : uTotalWords (2 * m) :=
  ⟨(m - 3, [3, 3]), mem_uTotalWords_iff.mpr ⟨by simp only [listSum]; omega, by simp⟩⟩

/-- **Strict Projected Kernel Containment (Proposition 3.8(b))**:
For every `m ≥ 4`, the projected map `brownPartialO` on `U_{2m}` has kernel strictly containing
`ℚ · f_2^m`, witnessed explicitly by `depthTwoWitness hm` (`w_m = f_2^{m - 3} f_3 f_3`), which
has odd-letter depth `2`, vanishes under every coordinate of `brownPartialO` (since `m - 3 ≥ 1`),
and satisfies `brownDeconc 3 w_m = (m - 3, [3]) ≠ 0`. -/
theorem ker_brownPartialO_strict {m : ℕ} (hm : 4 ≤ m) :
    Submodule.span ℚ {Pi.single (f2mWord (m := m)) (1 : ℚ)} <
      LinearMap.ker (brownPartialO (m := m) (by omega)) := by
  have h3 : 3 ≤ m := by omega
  have hodd : ∀ j : Fin (m - 2), oddPairWord h3 j ≠ f2mWord (m := m) := by
    intro j h
    have h0 := congrArg (fun x : uTotalWords (2 * m) => x.val.1) h
    change 0 = m at h0
    omega
  have hdiff : ∀ j : Fin (m - 2), oddPairWord h3 j ≠ depthTwoWitness hm := by
    intro j h
    have h0 := congrArg (fun x : uTotalWords (2 * m) => x.val.1) h
    change 0 = m - 3 at h0
    omega
  have hw : depthTwoWitness hm ≠ f2mWord (m := m) := by
    intro h
    have h0 := congrArg (fun x : uTotalWords (2 * m) => x.val.1) h
    change m - 3 = m at h0
    omega
  apply lt_of_le_not_ge
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    apply LinearMap.mem_ker.mpr
    funext j
    rw [brownPartialO_apply, Pi.single_eq_of_ne (hodd j)]
    rfl
  · intro hle
    have hproj : Pi.single (depthTwoWitness hm) (1 : ℚ) ∈ LinearMap.ker (brownPartialO h3) := by
      apply LinearMap.mem_ker.mpr
      funext j
      rw [brownPartialO_apply, Pi.single_eq_of_ne (hdiff j)]
      rfl
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (hle hproj)
    have h0 := congrFun hq (depthTwoWitness hm)
    simp [Pi.single_eq_of_ne hw] at h0

end ZagierDZ
