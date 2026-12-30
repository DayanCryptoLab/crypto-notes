# Verifying the SD_590_0 result

Run the commands from this directory (`verification/`) unless a step says otherwise. The first two steps need only Python 3. The third and the fourth also need NumPy, CuPy and an NVIDIA GPU.

## 1. Check the answer (one second)

```
python -I independent_check.py SD_590_0 answer_SD_590_0.txt
```

Expected output, with exit code 0:

```
file answer_SD_590_0.txt: n=590, weight 72 (at most 72 required), H*e == s: True  ->  ACCEPTED
```

The checker reads the instance file itself: n on line 2, w on line 6, the n/2 non-identity columns of H on lines 7 to 7 + n/2, and the syndrome s on the last line. It forms e from the answer, counts its weight and computes H·e by adding columns. It shares no code with the solver.

A wrong answer is rejected with exit code 1. For example, an answer in which one of the 1s is moved to another position gives `weight 72 (at most 72 required), H*e == s: False  ->  REJECTED`.

## 2. Recompute the numbers of the model (one second)

```
python -I -c "import sys, math; sys.path.insert(0, '../src'); import proj_model as m; r = m.analyse(590, 295, 72, 3, 20, 14, 12); print('%.4e %.2f %.2f %.0f' % (r['p_lo'], -math.log2(r['p_lo']), r['log2_time'], r['round_cost']))"
```

Expected output:

```
7.9631e-11 33.55 69.74 133014049
```

The four numbers are the lower bound on the probability that one round succeeds, the expected number of rounds per solve as a power of two, the bit operations per solve as a power of two (the model counts n bit operations per word operation), and the word operations of one round.

## 3. Rerun the checks against the reference implementation (a few minutes)

```
cd ../src
python -I -u proj_validate.py --fast --full-planted ../verification/p295_72.txt --truth ../verification/p295_72_truth.txt --full-instance ../verification/SD_590_0 --fa 20 --flam 14 --fj 12
cd ../verification
```

The expected last two lines are

```
SUMMARY: 24 checks, 0 failed
RESULT: PASS
```

The seven groups of checks are:

- **A, B:** one round of the kernel agrees with the NumPy reference `proj_ref.py`, on eight small instances; the elimination is checked word by word.
- **C, D, E:** planted instances are solved, and how often a planted error is found is compared with the model.
- **F:** on a planted instance of the full size, `p295_72.txt`, the planted error is found in every prescribed round. With the default settings the output reports `380 prescribed rounds ... planted error found in 380`.
- **G:** on the real instance, the size of the lists and the number of candidates of a round are compared with the model. The last digits change from run to run because the rounds are random; the output has the form `|T1| 40452x per round (model 404523), collisions per round 11985xxxx (model 119852676); rank failures 0, aborts 0, failed Q checks 0`.

The script writes scratch files to `test/out_validate` beside itself unless `--out DIR` is given.

Recorded outputs of this command:

- `validate_rerun_20261225.log`: run on 25 December 2026 on a laptop RTX 4090 with the command above.
- `validate_run_params.log`: run on 15 December 2026 on the same laptop, with 1,520 prescribed rounds in check F.
- `validate_platform.log`: run on 13 December 2026 on one of the platform's RTX 4090 cards, with the two full-size checks at the parameters (3, 21, 17, 24).

## 4. Records of the run, and repeating a solve

- `RESULT.json`: the record written by the program that managed the cards: answer found and verified, weight 72, the card that found it, its seed, the rounds on that card and the totals of the run.
- `status_card18.json`: the last status written by the solver on that card: 336,336,298 rounds, 1,421.8 rounds per second, 0 rank failures, 0 aborts, 0 invalid answers.
- `solve_card18_excerpt.txt`: the first and the last lines of that solver's log.
- `rates_platform.log`: the rate per card measured on the platform's RTX 4090 for nine sets of parameters. The block that begins `== 3 20 14 12` is the set of the solve: 1,478 rounds per second, followed by the cycle counts of the phases of a round.

A solve can be repeated with

```
cd ../src
PROJ_FAST=1 python -I -u proj_gpu.py solve ../verification/SD_590_0 <output directory> --b 3 --a 20 --lam 14 --j 12 --seed-time --max-sec 1000000 --status <output directory>/status.json
cd ../verification
```

The search is random and each run uses its own seed, so the number of rounds differs from run to run. On one RTX 4090 expect about 1,478 rounds per second. The model gives 1.26 × 10¹⁰ rounds on average for a solve, about 98 days on one card and about 3 days on 32 cards. The recorded run used 15 to 39 cards for 68 h 19 min. The solver checks an answer before it writes it as `<output directory>/answer_SD_590_0_<seed>.txt`; step 1 checks that file. Without `--max-sec` the solver stops after 10 seconds.

## 5. Files

| File | Content |
| --- | --- |
| `SD_590_0` | the instance, as published by decodingchallenge.org |
| `answer_SD_590_0.txt` | the answer, one line of 590 digits |
| `independent_check.py` | the checker of step 1 |
| `p295_72.txt`, `p295_72_truth.txt` | a planted instance of the full size and its planted error, for check F |
| `../src/sd590_fast.cu` | the GPU kernel |
| `../src/proj_gpu.py` | the host program |
| `../src/proj_model.py` | the probability model |
| `../src/proj_ref.py` | the NumPy reference implementation |
| `../src/proj_validate.py` | the checks of step 3 |
| `../src/manager.py` | the program that managed the cards |
| `../note.pdf` | the full note |
