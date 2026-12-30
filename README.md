# Sharp Airy corrections for cube spectra and extremal Gál matrices

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University)  
Research preprint · 30 December 2026 · [v1.0.0](https://github.com/Kohze/airy-corrections-gal-matrices/releases/tag/v1.0.0) · [Correspondence](mailto:robin@vaionex.com)

[Read the PDF](https://github.com/Kohze/airy-corrections-gal-matrices/releases/download/v1.0.0/Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices.pdf) · [LaTeX](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices.tex) · [BibTeX](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices.bib) · [Download all files](https://github.com/Kohze/airy-corrections-gal-matrices/releases/download/v1.0.0/Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices-source.zip)

We derive an Airy correction for the largest spectral radius at a prescribed size in the binary cube. A comparison for products transfers a quantitative bound to extremal Gál matrices on squarefree integers for fixed exponents above one half.

The binary argument applies to arbitrary supports. The weighted comparison requires additional uniform estimates. The final example describes a limitation of arguments based on coarse prime counts.

## Formal checks

The modules check finite projection and tensor inequalities under specified hypotheses, a differential identity and steps in the transform argument. The analytic estimates and arithmetic transfer rely on written proofs.

[AiryBarrier.lean](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/lean/AiryBarrier.lean) (8) · [Calibration.lean](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/lean/Calibration.lean) (8) · [Curvature.lean](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/lean/Curvature.lean) (7) · [Score.lean](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/lean/Score.lean) (6) · [Transport.lean](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/lean/Transport.lean) (9) · [Witness.lean](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/lean/Witness.lean) (3)

The 41 [axiom reports](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/evidence/lean.txt) concern selected declarations. The [kernel log](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/evidence/kernel.txt) records the replay of all 6 modules by Lean with Mathlib as an imported dependency. The principal theorems rely on the written proofs.

## Reproduce the checks

Extract the [source archive](https://github.com/Kohze/airy-corrections-gal-matrices/releases/download/v1.0.0/Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices-source.zip) and run the [manifest check](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/verify.py) in its top-level directory before rebuilding. This checks the distributed bytes and recorded reports.

```sh
python -B verify.py
```

Use a working copy for the remaining commands. They regenerate [evidence files](https://github.com/Kohze/airy-corrections-gal-matrices/tree/v1.0.0/evidence) or the PDF. Timestamps, line endings and floating-point results may vary. Use Python 3.11 with assertions enabled and the versions listed in [requirements.txt](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/requirements.txt).

```sh
python -m pip install -r requirements.txt
python -B checks/cube.py
python -B checks/flow.py
python -B checks/calibration.py
```

For the [Lean replay](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/checks/lean.py) use Git, Lean 4.34.1 through elan and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with dependencies under `.lake/packages`. Replace the last argument below with the checkout directory. The script checks the revision, treats warnings as errors, checks the axiom lists and runs leanchecker.

```sh
python -B checks/lean.py --mathlib PATH_TO_BUILT_MATHLIB
```

## Build the paper

Use pdfLaTeX with the packages listed in the [preamble](https://github.com/Kohze/airy-corrections-gal-matrices/blob/v1.0.0/Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices.tex). Keep the evidence directory alongside the source and run the command three times for cross-references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error Sharp-Airy-Corrections-for-Cube-Spectra-and-Extremal-Gal-Matrices.tex
```

## Generative AI disclosure

OpenAI Codex contributed substantially to the mathematical development, proof checking, literature search, exposition, Lean files and numerical tests. This preprint awaits independent mathematical and author review.
