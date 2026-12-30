import QMC.Introduction

/-!
Main Theorem 1.1 of the 49-page manuscript (note.pdf, page 4).
Compile with "lake env lean MainTheorem.lean" after building the reviewed QMC project.

Star.raw and Star.sym are the two unnormalized squared discrepancy integrals.
Star.sym indexes by an integer and a Boolean, so equal points retain both copies.
The constants of the finite bounds are quantified before the solution and path.
-/

noncomputable section
namespace QMC.MainTheorem
open Real Filter QMC.Star QMC.Markov QMC.Introduction

/-- The generator congruence, without a coprimality assumption. -/
def Generator (x y n g : ℕ) : Prop :=
  0 < g ∧ g < n ∧ y*g ≡ x [MOD n]

/-- Existence of paths, uniqueness of the generator, and uniform finite estimates. -/
def AtEverySolution (k : ℕ) : Prop :=
  ∃ R c C d B : ℝ, 0 < R ∧ 0 < c ∧ 0 < C ∧ 0 < d ∧ 0 < B ∧
  ∀ x y n : ℕ, 0 < x → x ≤ y → y < n → Equation k x y n →
    (∃ t U W H, Path k t x y n U W H) ∧
    (∃! g : ℕ, Generator x y n g) ∧
    ∀ g : ℕ, Generator x y n g → Nat.Coprime g n ∧
      ∀ (t : ℕ) (U W H : ℤ), Path k t x y n U W H →
        let L := log (n : ℝ)
        let S := ((k : ℝ) - 3)^2 * (H : ℝ)^2
        |raw n g - S/36| ≤ R*(1+L) ∧
        c*(L+S) ≤ raw n g ∧ raw n g ≤ C*(L+S) ∧
        d*L ≤ sym n g ∧ sym n g ≤ B*L

/-- The comparison is along a given sequence, with eventually uniform constants. -/
def OptimalOrder (N : ℕ → ℕ) (err : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀,
    a * √(log (N j : ℝ)) / N j ≤ err j ∧
    err j ≤ b * √(log (N j : ℝ)) / N j

def ScoreBound (N : ℕ → ℕ) (H : ℕ → ℤ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀,
    |(H j : ℝ)| ≤ K * √(log (N j : ℝ))

def ordinaryError {k : ℕ} (p : Family k) (j : ℕ) : ℝ :=
  √(raw (p.N j) (p.g j)) / (p.N j : ℝ)

def reflectedError {k : ℕ} (p : Family k) (j : ℕ) : ℝ :=
  √(sym (p.N j) (p.g j)) / (2 * (p.N j : ℝ))

theorem finite_part (k : ℕ) (hk : 3 ≤ k) : AtEverySolution k := by
  have hr := remainder_pos k
  have hc := cap_pos (100*k)
  refine ⟨remainderConst k, 1/(1060+110592*remainderConst k),
    1+3*remainderConst k, 1/1024, 3*(cap (100*k)+3),
    hr, by positivity, by positivity, by norm_num, by positivity, ?_⟩
  intro x y n hx hxy hyn he
  obtain ⟨t₀, U₀, W₀, H₀, p₀⟩ := reachable hk hx hxy hyn.le he
  refine ⟨⟨t₀,U₀,W₀,H₀,p₀⟩, ?_, ?_⟩
  · obtain ⟨g,⟨hg,hgn,_,h⟩,uniq⟩ := he.generator hk hx hxy hyn
    refine ⟨g,⟨hg,hgn,h⟩,?_⟩
    rintro g' ⟨hp,hl,hg'⟩
    exact uniq g' ⟨hp,hl,p₀.generator_coprime hg',hg'⟩
  · rintro g ⟨hg,hgn,h⟩
    refine ⟨p₀.generator_coprime h,?_⟩
    intro t U W H p
    obtain ⟨_,hlo,hup,hslo,hsup⟩ := full_tree p hk hg hgn h
    dsimp only
    refine ⟨?_,?_,hup,?_,hsup⟩
    · simpa only [amplitude, div_pow, mul_pow, show (6:ℝ)^2=36 by norm_num]
        using p.star_estimate hk hg hgn h
    · rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 1060+110592*remainderConst k)]
      exact hlo
    · linarith only [hslo]

/-- Family k supplies a path and its generator at every index, with N tending
to infinity. There is no nesting or single-branch assumption on the paths. -/
theorem main_theorem_1_1 (k : ℕ) (hk : 3 ≤ k) :
    AtEverySolution k ∧
    ∀ p : Family k,
      (k = 3 → OptimalOrder p.N (ordinaryError p)) ∧
      (4 ≤ k → (OptimalOrder p.N (ordinaryError p) ↔ ScoreBound p.N p.H)) ∧
      OptimalOrder p.N (reflectedError p) := by
  refine ⟨finite_part k hk, ?_⟩
  intro p
  refine ⟨?_,?_,?_⟩
  · intro h
    subst k
    simpa only [OptimalOrder, ordinaryError, areaRate, Filter.eventually_atTop, one_mul]
      using area_classical p
  · intro h
    simpa only [OptimalOrder, ordinaryError, ScoreBound, areaRate, small,
      Filter.eventually_atTop, one_mul] using area_criterion p h
  · simpa only [OptimalOrder, reflectedError, areaRate, Filter.eventually_atTop]
      using area_reflected p hk

#print axioms main_theorem_1_1
end QMC.MainTheorem
