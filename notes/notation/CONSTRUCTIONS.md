# Constructions

The notation is explained in `GUIDE.md`. Entries are in dependency order.

## Contents

- [Primitives](#primitives)
- [π](#π)
- [√a](#a)
- [log₂ a](#log₂-a)
- [2ᶜ](#2ᶜ)
- [aᵇ](#aᵇ)

---

## Primitives

| primitive | what it does | in PowerPoint | in `Defs.lean` |
|---|---|---|---|
| $+ \; - \; \times \; \div$ | arithmetic on constructed numbers | taken as given | `add`, `sub`, `mul`, `div` |
| $\mathrm{Line}(P, Q)$ | line segment from P to Q | Line tool | an edge of a `rectangle`, cropped |
| $\mathrm{Circle}(C, r)$ | circle with centre C and radius r | Oval, width = height = 2r | `ellipse` |
| $\mathrm{PolynomialGraph}(p)$ | the curve $y = p(x)$; $p$ of degree $\le 6$, rational coefficients | chart with a polynomial trendline | `poly_graph` |
| $\mathrm{ExpGraph}$ | the curve $y = 2^x$ | chart with an exponential trendline through $(0, 1)$, $(1, 2)$ | `exp_two` |
| $C_{[x_{\min},\,x_{\max}]\,[y_{\min},\,y_{\max}]}$ | the part of C inside the rectangle $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ | taken as given | `restrict` |
| $\mathrm{Length}(C)$ | the length of the curve C | taken as given | `arc_length` |
| $\mathrm{Crossing}(C, D)$ | the single point where C and D cross | read the crossing point | `inter_x`, `inter_y` |

---

## π

$\mathrm{UnitCircle} := \mathrm{Circle}\big((0, 0), 1\big)$

$\pi := \mathrm{Length}\big(\mathrm{UnitCircle}_{[-1,\,1]\,[0,\,1]}\big)$

---

## √a

$\sqrt{a} := \mathrm{Crossing}\big(\mathrm{PolynomialGraph}(x^2),\ \mathrm{Line}((0, a), (N, a))\big).x \qquad a > 0$

- $N$ : a whole number larger than $\sqrt{a}$

Example: $\sqrt{2}$

$\sqrt{2} = \mathrm{Crossing}\big(\mathrm{PolynomialGraph}(x^2),\ \mathrm{Line}((0, 2), (2, 2))\big).x \approx 1.414$

---

## log₂ a

$\log_2 a := \mathrm{Crossing}\big(\mathrm{ExpGraph},\ \mathrm{Line}((-N, a), (N, a))\big).x \qquad a > 0$

- $N$ : a whole number larger than $\lvert \log_2 a \rvert$

---

## 2ᶜ

$2^c := \mathrm{Crossing}\big(\mathrm{ExpGraph},\ \mathrm{Line}((c, 0), (c, N))\big).y$

- $N$ : a whole number larger than $2^c$

---

## aᵇ

$a^b := 2^{\,b \cdot \log_2 a} \qquad a > 0$

Example: $3^{1/2}$

$\log_2 3 = \mathrm{Crossing}\big(\mathrm{ExpGraph},\ \mathrm{Line}((-2, 3), (2, 3))\big).x \approx 1.585$

$3^{1/2} = 2^{\frac{1}{2}\log_2 3} = \mathrm{Crossing}\big(\mathrm{ExpGraph},\ \mathrm{Line}((\tfrac{1}{2}\log_2 3, 0), (\tfrac{1}{2}\log_2 3, 2))\big).y \approx 1.732$
