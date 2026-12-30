# 000003: Semi-Free-Start Collisions on 7-Round AES-128-MMO

By Dayan Crypto Lab, Tsinghua University, using the GLM model.

We study semi-free-start (SFS) collisions on 7-round standard FIPS-197 `AES-128` in Matyas–Meyer–Oseas (MMO) mode, finding a chaining value $H_0$ and distinct message blocks $M_1 \neq M_2$ satisfying $E_{H_0}^{(7)}(M_1) \oplus M_1 = E_{H_0}^{(7)}(M_2) \oplus M_2$ (equivalently $\Delta C = \Delta M \neq 0$ with $\Delta K_r = 0$ for all $r \in \{0,\dots,7\}$, standard round constants, and no `MixColumns` in Round 7). Prior rebound and meet-in-the-middle cryptanalysis reached theoretical complexities of $2^{56}$ (Dong et al., CRYPTO 2022) and $2^{60}$ (Chen et al., ASIACRYPT 2025), leaving practical 7-round collisions open.

**Collapsing the 4-round inbound core (Rounds 2–5) across all five `MixColumns` layers yields an exact 112-equation $\mathbb{F}_2$-linear system of rank $66 + B_4$ in $67 + B_4$ affine parameters, giving practical 7-round SFS collisions in $\approx 2^{30.20}$ evaluations of 7-round `AES-128` and $< 0.3\text{–}6.5\,\text{MiB}$ of RAM (under the standard independent-round Markov heuristic), verified by both a concrete 7-round collision witness and an 8-thread C11 solver (`8.34 s` wall-clock per $2^{30}$-pair trail, `32.5 s` wall-clock / `85.3 core-s` expected per collision on an 8-core Apple M1 Pro).**

Key results summarized in the [full note](./note.pdf) and reproduced by the self-contained C11 suite in [`src/`](./src/):

- **Exact 4-round, 5-`MixColumns` $\mathbb{F}_2$ linearization ($N_{\mathrm{unord}} = 2^{10+B_4}$).** Using the truncated 7-round backbone `(0x8124, 0x0b0e, 0xdd70, 0xffff, 0x2184, 0x0100, 0x0f00)` (44 active S-boxes: 35 inbound, 9 outbound), $\mathbb{F}_2$-affine parameterization of the 35 active S-boxes reduces Rounds 2–5 to 14 byte equations (112 bit equations) in $\mathbf{b} = (\mathbf{p}, \mathbf{q}, \mathbf{w}) \in \mathbb{F}_2^{67+B_4}$ and 7 nonlinear bytes $\mathbf{z} = (X_3[7,9,13], K_3[12..15]) \in \mathbb{F}_2^{56}$. The linear matrix has exact rank $66 + B_4$ with 1D kernel spanned by the global pair-swap vector $\mathbf{v}_{\mathrm{swap}} = (\mathbf{1}_{35}, \mathbf{0}_{B_4}, \mathbf{0}_{32})$; fixing one active swap bit ($p_0 = 0$) breaks swap symmetry losslessly and leaves $46 - B_4$ nonlinear bit equations on 56 bits, matching the Markov count $2^{10 + B_4}$ unordered pairs per concrete trail.
- **High-$B_4$ trail catalog and staircase filtration.** Exhaustive Round-5 (`255`, `128,520`, and `8,096,760` transitions with 4, 3, and 2 four-solution S-boxes) and Round-2 tuple catalogs (`0 / 5 / 894 / 106,401` distinct $(u,v,w)$ triples peaking at $B_2 = 6/5/4/3$), combined with 64-bit bitset-screened column meet-in-the-middle, produce 49 verified concrete trails in [`src/top_trails.h`](./src/top_trails.h): the reference $B_4 = 15$ witness trail ($2^{25}$ pairs), 8 distinct $B_4 = 20$ trails ($2^{30}$ pairs each), and 40 $B_4 = 19$ trails (all with $4/4$ four-solution S-boxes in Round 5). On entry 6 ($B_4 = 20$, split `4–4–9–3`), the staircase filtration basis achieves $32\times$ right-side hash-table reuse.
- **Exact two-round outbound probability and four-stage early-abort verifier.** Across Rounds 6, 7, and 1, the exact Markov outbound collision probability is $P_{\mathrm{out}} \approx 1/255^4 \approx 2^{-31.977}$ (with $> 98\%$ of mass from `DDT = 2` Round-6 transitions, and expected pair count per collision invariant at $P_{\mathrm{out}}^{-1} \approx 2^{31.977}$). Canceling all four Round-7 key-schedule `SubWord` S-boxes by XOR-difference invariance, applying exact two-round reachability ($255/255$ nonzero Round-6 transitions vs. only $2\text{–}9$ of $127$ DDT-valid transitions under single-round compatibility, which rejects even the `DDT = 4` transition on all nine catalog trails) followed by the 4-byte Round-7 DDT filter ($(127/255)^4 \approx 6.155\%$ pass rate) and two-column Round-1 `MixColumns` elimination ($65{,}536/4{,}129{,}024 = 1/63.004$ hit ratio per column) rejects $99.9985\%$ of pairs before full reconstruction (`33,557,334` $\to$ `502`, a $66{,}847\times$ reduction on the reference trail, averaging `32.56` analytical S-boxes/pair vs. `208` minimal or `304.0` full C11 reconstruction).
- **Verified 7-round collision witness and live 8-thread solver.** An independent zero-dependency auditor verifies our concrete witness (44 active S-boxes, 15 of `DDT = 4`, 29 of `DDT = 2`, exact differential probability $2^{-293}$). On an 8-core Apple M1 Pro, an exhaustive $2^{30}$-pair sweep of entry 6 (`1,073,740,159` pairs) completes in `8.34 s` wall-clock (`21.87 core-s`, `49.09 M pairs/core-s`, `20.4 ns/pair/core`, `128.72 M pairs/s` aggregate, `32.69` S-boxes/pair, `6.51 MiB` RAM), scaling by $P_{\mathrm{out}}^{-1}/N_{\mathrm{unord}} = 3.90$ to $\approx 85.3\,\text{core-s}$ ($\approx 32.5\,\text{s}$ wall-clock at the measured 8-thread concurrency) expected per collision.

## How the 4-round inbound core collapses linearly across five MixColumns layers

Standard rebound approaches treat the `MixColumns` layers of Rounds 2–5 separately and appear to hit a degrees-of-freedom barrier on 7-round single-key `AES-128-MMO` (where every active S-box difference must also be consistent with $\Delta K_r = 0$). Because the AES S-box is $\mathbb{F}_2$-affine equivalent to field inversion in $\mathbb{F}_{2^8}$, every valid transition $\mathrm{DDT}(\Delta x, \Delta y) \in \{2, 4\}$ forms an exact 1D or 2D $\mathbb{F}_2$-affine subspace. Parameterizing all 35 active Round-2–5 S-boxes by $(\mathbf{p}, \mathbf{q}) \in \mathbb{F}_2^{35 + B_4}$, keeping the four inactive Column-0 bytes $Y_3[0..3]$ as 32 linear variables $\mathbf{w}$, and isolating the 7 genuinely nonlinear bytes $\mathbf{z} = (X_3[7,9,13], K_3[12..15])$ collapses all five `MixColumns` layers into the 14-byte (112-bit) $\mathbb{F}_2$-linear coupling system of [Section 2](./note.pdf).

Direct RREF proves $\mathrm{rank}_{\mathbb{F}_2}(M_{\mathrm{lin}}) = 66 + B_4$ on $67 + B_4$ linear variables across all 49 concrete trails; the single kernel vector $\mathbf{v}_{\mathrm{swap}} = (\mathbf{1}_{35}, \mathbf{0}_{B_4}, \mathbf{0}_{32})$ simply exchanges the two endpoints of an unordered pair $\{(Y_3, K_3), (Y_3', K_3')\}$ without touching $\mathbf{z}$. Fixing $p_0 = 0$ eliminates the nullspace without discarding any unordered pair, leaving $n_q = 46 - B_4$ independent nonlinear bit equations in 56 bits and generically $2^{10 + B_4}$ unordered compliant pairs per concrete trail.

## Comparison with prior 7-round AES-128-MMO SFS collision attacks

Time complexity is measured uniformly in **7-round `AES-128` evaluations** (one evaluation = 7 standard rounds = 112 S-box lookups, following Dong et al., CRYPTO 2022).

| Method | Rounds | Time (`7r-AES`) | Memory | Status |
| :--- | :---: | :---: | :---: | :--- |
| Generic birthday bound | 7 | $2^{64}$ | $O(1)$ | Theoretical |
| Rebound / Super-Sbox (Mendel et al., FSE 2009; Gilbert–Peyrin, FSE 2010) | 7 | $\sim 2^{72}$ / $\sim 2^{64}$ | $2^{16}\text{–}2^{32}$ | Theoretical |
| Triangulation rebound (Dong et al., CRYPTO 2022) | 7 | $2^{56}$ | $2^{16}$ | Theoretical |
| Meet-in-the-middle collision (Chen et al., ASIACRYPT 2025) | 7 | $2^{60}$ | $2^{60}$ | Theoretical |
| **This work** | **7** | **$\approx 2^{30.20}$** | **$< 0.3\text{–}6.5\,\text{MiB}$** | **Verified witness + C11 solver** |

On entry 6 of `top_trails.h` ($B_4 = 20$, split `4–4–9–3`, $2^{30}$ pairs/trail, $\approx 1/3.90$ expected collisions/trail), our C11 solver runs at `49.09 M pairs/core-s` (`20.4 ns/pair/core`, `32.69` S-boxes/pair, `6.51 MiB` RAM), finishing an entire $2^{30}$-pair trail in `8.34 s` wall-clock (`21.87 core-s`) across 8 threads. On the reference $B_4 = 15$ trail, progressive early-abort verification beats naive full reconstruction by `10.11×` in CPU time (`32.68` vs. `304.00` S-boxes/pair) while reducing full inversions from `33,557,334` to `502` (`66,847×`).

## Scope, assumptions, and open problems

- **Deterministic facts:** the $\mathbb{F}_2$-affine S-box parameterization, the 112-equation linear rank $66 + B_4$ and lossless $p_0 = 0$ gauge fixing across all 49 trails, Round-7 key-schedule `SubWord` cancellation, the two-column Round-1 `MixColumns` elimination identities and combinatorial hit count $65{,}536 / 4{,}129{,}024$, and the concrete 7-round collision witness below hold unconditionally.
- **Heuristic assumptions:** the Markov pair count $2^{10 + B_4}$, the two-round outbound probability $P_{\mathrm{out}} \approx 1/255^4 \approx 2^{-31.977}$, and approximating the Stage-3 filter pass rate on cipher states by the uniform ratio $1/63.004$ assume standard independent-round and uniformity behavior.
- **Empirical measurements:** wall-clock runtimes (`8.34 s` per $2^{30}$-pair trail, `32.5 s` wall-clock / `85.3 core-s` expected per collision), core rates, and RAM footprints are measured on an 8-core Apple M1 Pro.
- **What remains open:** extending practical SFS collisions to 8-round `AES-128-MMO`, or converting SFS collisions into standard fixed-IV collisions on 7-round `AES-128-MMO` or Davies–Meyer, remains open.

## Verified 7-round collision witness

```text
H0   = 94e3928fed6920de101cffbb850bbb33
M1   = 862eaa82493a23d97d096f1a2a19522e
M2   = 862ef882492d23d934096f1a2a19521a
D    = d6c61a5aa20d682c64f86cc33cf5d571  (AES7_MMO(H0, M1) == AES7_MMO(H0, M2))
dM   = 00005200001700004900000000000034  (== dC != 0)
```

Verified from first-principles $\mathbb{F}_{2^8}$ arithmetic by [`src/verify_witness.c`](./src/verify_witness.c): 44 active S-boxes (`4 + 6 + 9 + 16 + 4 + 1 + 4`), 15 of `DDT = 4`, 29 of `DDT = 2`, exact differential probability $2^{-293}$, $\Delta K_r = 0$ for $0 \le r \le 7$.

## Where to find the details

- [Full note](./note.pdf) — Complete technical note covering the 7-round differential trail and 112-equation $\mathbb{F}_2$ linearization (Section 2), staircase filtration meet-in-the-middle and 49 verified concrete trails (Section 3), exact outbound probability $P_{\mathrm{out}}$ and four-stage early-abort verifier (Section 4), verified witness and Apple M1 Pro benchmarks (Section 5), and scope and reproducibility (Section 6).
- [Source files](./src/) — Self-contained, zero-dependency C11 verification suite (`Makefile`, `verify_witness.c`, `verify_theory.c`, `aes7r_mmo_solver.c`, `trail_finder.c`, and `top_trails.h`). Run `cd src && make test` to build with `-std=c11 -Wall -Wextra -Werror -O3` and reproduce the witness audit, all 112-equation rank and gauge-fixing checks across all 49 trails, exact trail probabilities, the exhaustive Round-1 Column-2 combinatorial proof, and live solver witness recovery; run `make compare-modes` or `make bench` to reproduce the Apple M1 Pro benchmarks.
