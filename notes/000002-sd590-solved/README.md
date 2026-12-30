# 000002: SD_590_0 solved by two-level information-set decoding with random projections

By Dayan Crypto Lab, Tsinghua University, using the GLM model.

Decodingchallenge.org maintains public instances of generic syndrome decoding, the problem that every code-based cryptographic scheme relies on to resist attackers. When this work began, its list of solved instances stopped at length 580 (November 2026), and the instance of the next length, SD_590_0, was open. The question here is whether an implementation of information-set decoding for consumer GPUs can solve it within days.

**SD_590_0 has a solution of weight 72. It was found in 68 h 19 min on 15 to 39 RTX 4090 cards (about 2,588 GPU-hours) by a two-level information-set decoding with random projections, it passes three independently written checks, and decodingchallenge.org has listed it since 16 December 2026 as the best solution for length 590.**

Three results support this.

- **The answer is correct.** The vector has weight 72 and satisfies H·e = s. The solver checked it before writing it, the program that managed the cards checked it again on a separate machine, and a laptop checked it with three programs written independently of the solver. `verification/independent_check.py` repeats the check in one second and needs only Python.
- **The search behaves as its model predicts.** The model expects 1.26 × 10¹⁰ rounds per solve; the run took 1.34 × 10¹⁰, which is 106.6 % of the mean. On the real instance one round has 404,525 list elements against 404,523 predicted and 119,855,271 candidate pairs against 119,852,676 predicted.
- **The speed was measured on the cards that ran the solve.** One RTX 4090 performs 1,478 rounds per second. Under one and the same test the first implementation ran at 124 rounds per second and the final one at 2,013, so the final kernel is 16 times faster and needs a quarter of the memory.

## What one round has to get right

An instance SD(n, k, w) of syndrome decoding consists of a binary matrix H with n − k rows and n columns and a vector s of n − k bits. A solution is a vector e of n bits with at most w ones (its *weight*) and H·e = s. For SD_590_0, n = 590, k = 295 and w = 72. The linear equations alone have far too many solutions; only the limit on the weight picks out the right one.

Information-set decoding (ISD) repeats a random round until it finds a solution. The round used here has the parameters (b, a, λ, J) = (3, 20, 14, 12) and six steps.

1. **Permute and eliminate.** The columns of H are permuted at random and row operations turn the first 295 columns into the identity. The matrix has the form [I | Q] and the syndrome becomes s′.
2. **Choose rows.** Twenty rows, called ra, are drawn at random. The *window* consists of the 295 columns of Q and the 20 identity columns of ra, 315 columns in all, split into a left half of 157 and a right half of 158.
3. **Labels.** A vector x on the window has a 20-bit *label*, computed from x and Q. The part of an error inside the window satisfies the 20 equations of ra exactly when its label equals s′ on ra.
4. **Build two lists.** All vectors of weight at most 3 are enumerated on each half: 645,114 on the left and 657,518 on the right. A random 20-bit target α is drawn. A left vector u and a right vector v form an element of the list T1 when the label of u + v is α, and an element of T2 when it is α ⊕ s′[ra]. Each list has about 404,523 elements. Any x1 from T1 and x2 from T2 satisfy the equations of ra.
5. **Project.** Twelve times, 14 of the remaining 275 rows are drawn at random, and the pairs (x1, x2) that agree on these 14 rows are kept. A wrong pair agrees with probability 2⁻¹⁴, so each projection keeps about 9.99 million pairs and a round ends with 1.2 × 10⁸ candidates.
6. **Weigh.** A candidate determines the whole error vector. It is accepted when that vector has weight at most 72.

A round finds a given solution when three conditions hold at once.

- The permutation leaves at most six errors in each half of the window.
- The part of the error inside the window equals x1 + x2 for some x1 in T1 and x2 in T2. One error can be split in many ways, and each split is another chance.
- The errors outside the window avoid all 14 rows of at least one of the twelve projections.

Two ideas in the round are inherited. Writing an error as a sum of two vectors is the representation technique of May, Meurer and Thomae, extended by Becker, Joux, May and Meurer (BJMM), who added that two ones placed where the error itself has a zero cancel and give further splits; the model counts these splits as well. Keeping pairs that agree on a random subset of the equations is the principle of the nearest-neighbour method of May and Ozerov. What this note tests is one particular combination of the two: a fixed structure of two levels in which only a = 20 equations must hold exactly. Section 2 of the full note defines the round and proves that every accepted candidate is a solution, and Section 3 proves that the three conditions above are sufficient.

## Why a looser error position pays for an approximate final join

BJMM and the round above differ in where the errors may be. BJMM needs all 72 errors inside a window of k + w = 367 columns. The round above needs at most six errors in each half of a 315-column window and lets the others lie on any of the remaining 275 identity columns. For a random permutation the first requirement holds with probability C(367, 72)/C(590, 72) ≈ 2⁻⁵³·⁶. The second holds with probability ≈ 2⁻³⁸·⁷, a sum over the splits with at most six errors in each half. The second requirement is about 2¹⁵ times more likely to hold.

The price is that the last 275 equations can no longer be matched exactly, because the errors on their identity columns are unknown. The final step becomes a search for a pair whose sum leaves few errors outside the window. Random projections suit that search. For a pair that belongs to a solution, let t ≤ 72 be the number of errors outside the window. The pair agrees on a random set of 14 rows with probability q_t = C(261, t)/C(275, t), and it survives at least one of J = 12 projections with probability g_t = 1 − (1 − q_t)^J.

| Errors outside the window, t | 60 | 66 | 72 |
| --- | --- | --- | --- |
| Survives one projection, q_t | 0.0290 | 0.0192 | 0.0126 |
| Survives one round, g_t | 0.297 | 0.208 | 0.141 |

A wrong pair survives one projection with probability 2⁻¹⁴ ≈ 0.000061. A pair of a solution is therefore 200 to 470 times more likely to be kept. Weighing every pair of the two lists would cost 1.64 × 10¹¹ tests per round. The projections leave 1.2 × 10⁸ candidates, 1,365 times fewer, and keep between 14 % and 30 % of the pairs that belong to solutions. The exchange is favourable because a round finds a solution with a probability below 10⁻¹⁰ in any case. Losing a constant factor of that size costs far less than making every round more than a thousand times more expensive.

The size λ of a projection and their number J trade rounds against work per round, and the exchange is nearly even. With λ = 14 and J = 8, 12 and 16, the model gives 3.08, 3.07 and 3.14 days per solve on 32 cards. Section 4 of the full note gives the derivation and the survival probabilities for five values of t.

The model of the round sums over all splits and weights, and it corrects for the dependence between the twelve projections with a second-order Bonferroni term. For a random syndrome it gives a lower bound of 7.96 × 10⁻¹¹ = 2⁻³³·⁵⁵ for the probability that one round succeeds, so a solve takes 2³³·⁵⁵ = 1.26 × 10¹⁰ rounds on average. A round costs 1.33 × 10⁸ word operations, 90 % of them in the projections. Counting, as the model does, n bit operations per word operation gives 2^69.7 bit operations per solve.

## What made the round fast on a consumer GPU

Testing 1.2 × 10⁸ candidates is most of the work of a round, so the implementation is built to make each candidate cheap. Three decisions matter. Their effect was measured on one card under the same test, with the parameters (3, 21, 17, 24).

- **No random access to device memory.** The base vectors are counted into 4,096 regions according to the lowest 12 bits of their label and written to each region in order. The candidates of a projection are written into 512 regions according to the highest nine bits of their projected label; the lowest five bits travel inside the 64-bit record. The first implementation kept hash tables in device memory. Replacing them by these sorted regions raised the rate from 124 to 1,008 rounds per second and reduced memory from 10.43 GB to 2.48 GB.
- **Images are computed once.** The value of a list element on the first 256 remaining rows occupies 32 bytes. It is computed once per region and kept in shared memory, so that testing a candidate reads 32 bytes instead of up to twelve columns.
- **The weight is tested in four stages.** The weight on 64, 128, 192 and 256 rows is compared with a limit, and the test stops at the first limit that is exceeded. A wrong candidate mostly stops after the first stage and costs about 1.1 block-cycles.

With all three, the same test ran at 2,013 rounds per second. At the parameters of the solve one card performs 1,478 rounds per second, and 89 % of a round goes into the projections: 12 % for writing the regions, 16 % for computing images and indexes and 60 % for testing candidates. Figure 1 of the full note shows the four stages of a round with these shares.

The parameters were chosen by this measured rate, not by the model's count of bit operations. The model counts fewer for (b, a, λ, J) = (3, 21, 17, 24), namely 2^68.5 against 2^69.7. On the GPU, sets with more projections of fewer rows run faster and take about 3.1 days on 32 cards.

## What is shown, and what remains open

**Proven.** Every candidate a round accepts is a solution, and a round reports a solution whenever the three conditions above hold. Both statements are proved in the full note for every instance. The second holds for the checking modes of the program without exception.

**Shown by computation, and repeatable.**

- SD_590_0 has the solution in `verification/answer_SD_590_0.txt`. It has weight 72 and satisfies H·e = s.
- The program does what the six steps describe. Twenty-four checks against a NumPy reference implementation pass on a laptop and on the platform's cards. On the real instance the size of the lists and the number of candidates agree with the model within 0.003 %.

**Dependent on a model.** The expected number of rounds assumes that the instance behaves like a random code. The run is one sample: it took 1.066 times the mean, and under the geometric distribution about 34 % of solves take at least that long.

**Not covered.**

- **The limits of the four weight stages.** In solve mode they are statistical, 29, 45, 68 and 86, and they can reject a true solution. The checks against the reference use exact limits instead. A hypergeometric estimate says the statistical limits keep 99.95 % of the true solutions with 72 errors outside the window, and 99.9999 % when weighted as in the model. This is a calculation, not a measurement at full size.
- **The comparison with BJMM.** The factor 2¹⁵ above compares one condition by counting. No BJMM implementation was run on this instance, and the record for length 580 was set by a two-level BJMM decoder on other hardware (40 GH200 cards, 2 h 49 min). Whether the design is faster than BJMM at this length is therefore open. This note claims a solved instance and a measured rate, not a speed-up.
- **Other lengths.** Instances of length 600 and above remain unsolved. Whether the same design is the right one for them, and how it behaves asymptotically, has not been examined.

The result concerns an instance of length 590. The parameters of deployed code-based schemes, such as those standardised by NIST, are far larger, and solving SD_590_0 does not affect them.

## Where to find the details

- [Full note](./note.pdf) — Section 2: one round, with the proof that every accepted candidate is a solution. Section 3: when a round finds a solution, and the lower bound of the model. Section 4: the comparison with BJMM. Sections 5 and 6: implementation and validation. Section 7: scope, limitations and the commands that reproduce the checks. Appendix A: constants.
- [Source files](./src/) — `sd590_fast.cu` and `proj_gpu.py` are the kernel and its host program (the speed and the solve). `proj_model.py` is the probability model (2^33.55 rounds, 2^69.7 bit operations). `proj_ref.py` is the NumPy reference implementation and the answer check. `proj_validate.py` runs the checks A to G. `manager.py` assigned the cards and verified the answer before releasing them.
- [Verification instructions](./verification/README.md) — check the answer in one second, recompute the numbers of the model and rerun the checks, with the expected outputs.
