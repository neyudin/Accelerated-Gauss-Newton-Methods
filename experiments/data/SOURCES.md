# Data sources

All files in this directory are unmodified copies of public data. Preprocessing (standardization of the WDBC features and
label encoding) is done by the experiment code. The other instances of the paper are generated from fixed seeds.

| File | Source | Used for |
|---|---|---|
| `Bennett5.dat`, `BoxBOD.dat`, `Eckerle4.dat`, `Lanczos1.dat`, `MGH09.dat`, `MGH10.dat`, `Misra1a.dat`, `Rat43.dat`, `Thurber.dat` | NIST Statistical Reference Datasets (StRD), nonlinear regression, downloaded from `https://www.itl.nist.gov/div898/strd/nls/data/LINKS/DATA/<name>.dat` | Deterministic benchmark: data, both certified starting points and the certified residual sum of squares |
| `wdbc.data`, `wdbc.names` | Breast Cancer Wisconsin (Diagnostic), UCI Machine Learning Repository, DOI [10.24432/C5DW2B](https://doi.org/10.24432/C5DW2B), license [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [dataset page](https://archive.ics.uci.edu/dataset/17/breast+cancer+wisconsin+diagnostic) | Two logistic residual vectors and two $\ell_1$-regularized logistic regressions |
| `hudson-bay-lynx-hare.csv` | Hudson Bay lynx and hare pelt records for 1900–1920, the file of the Stan case study by Carpenter (2018), downloaded from the [Stan example-models repository](https://raw.githubusercontent.com/stan-dev/example-models/master/knitr/lotka-volterra/hudson-bay-lynx-hare.csv); its header cites lecture notes by P. Howard as the source | Lotka–Volterra fit with numerically integrated (inexact) residuals and Jacobians |

To verify the files, run the following command in this directory:

```sh
shasum -a 256 -c SHA256SUMS
```
