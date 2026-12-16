# Computational checks

These programs test the research draft and small instances. The Lean proof has no dependency on Python, enumeration, or these logs.

## Reproduce all eight checks

With Python 3.12, run the following from the repository root.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r validation/requirements.txt
.venv/bin/python validation/verify.py
```

The runner compares the output of each program with its recorded text file and stops on an error. The three programs under `original/` are retained because the runner and the per-vertex test use them. Use normal Python settings with assertions enabled.

| Program | Scope |
| --- | --- |
| [exact.py](exact.py) | Exhaustive optimization over 6,768,176 signings of 2,283 unrooted trees of orders 5 through 13. Also checks double stars, rooted targets, and seeded random samples. |
| [recursive.py](recursive.py) | Exact conditional expectations and direct enumeration for the probabilistic construction in the draft. |
| [even_vertices.py](even_vertices.py) | Exception counts at each even vertex, using the original distribution code. |
| [cases.py](cases.py) | Admissibility of root and edge choices, including the case split used in Sections 3–6. |
| [margins.py](margins.py) | Scalar inequalities for orders 5 through 399. |
| [original/check_signing.py](original/check_signing.py) | Rooted shapes and target counts through order 13. |
| [original/check_trees.py](original/check_trees.py) | Signing witnesses through order 15 and 600 seeded larger examples. |
| [original/check_identities.py](original/check_identities.py) | Symbolic polynomial identities. |

The [exact results](exact.txt) give maxima of 8, 13, 18, 26, 34, 43, 54, 66 and 78 for orders 5 through 13 respectively. The number of maximizing shapes is 2, 2, 3, then one at each remaining order.

The [case log](cases.txt) includes 46 apparent failures from deliberately applying the Section 6 estimate without its hypotheses. All 46 root choices belong to the large-color-class case in Section 4. All eligible choices passed.
