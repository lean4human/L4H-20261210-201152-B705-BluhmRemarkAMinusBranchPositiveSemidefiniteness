# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positive semidefiniteness of the minus branch in Bluhm et al., Remark A.2

## Original statement

    Remark A.2 reports a numerical observation about this matrix. Is $C_{6,-}(\theta)$ positive semidefinite for every $\theta\in[\pi/8,\pi/2]$? Equivalently, does $v^{\mathsf{T}}C_{6,-}(\theta)v\ge 0$ hold for every such $\theta$ and every $v\in\mathbb{R}^2$?

## Source or original work

    Andreas Bluhm, Eric Evert, Igor Klep, Victor Magron, and Ion Nechita. Inclusion constants for free spectrahedra with applications to quantum incompatibility. arXiv:2512.17706v1 (2025). Appendix A, Remark A.2, first sentence, p. 57. The proof of Theorem A.1 defines the root and matrix on pp. 54–55.

## Definitions and assumptions

    Let $\theta\in[\pi/8,\pi/2]$ be a real angle in radians. Define the quantities and real symmetric matrix in the proof of Theorem A.1 by
    
    $$
    \begin{aligned}
    r&=\sqrt{3},&
    \eta_1&=12+7r,&
    \eta_2&=54+31r,\\
    \zeta_1(\theta)&=12(2+r)\sin\theta-4r,\\
    \zeta_2(\theta)&=\sqrt{6}\,\sqrt{
      8\eta_1\sin\theta+6\eta_1\sin(2\theta)+6\eta_2\cos\theta+
      6(2+r)\cos(2\theta)+181r+318},\\
    \zeta_3(\theta)&=-6\sin\theta+12(2+r)\cos\theta+14r+21.
    \end{aligned}
    $$
    
    $$
    \beta_-=\frac{\zeta_1(\theta)-\zeta_2(\theta)}{\zeta_3(\theta)},
    \qquad
    \alpha=\frac{2}{6+4r+r\beta_-^2}.
    $$
    
    $$
    C_{6,-}(\theta)=\frac12
    \begin{pmatrix}
    -\cos\theta+2\alpha+1 & -\sin\theta+2\alpha\beta_-+\frac2r-1\\
    -\sin\theta+2\alpha\beta_-+\frac2r-1 & \cos\theta+2\alpha\beta_-^2-1
    \end{pmatrix}.
    $$
