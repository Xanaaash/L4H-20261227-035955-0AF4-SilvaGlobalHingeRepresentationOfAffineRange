# Global hinge representation of the range of affine functions

## Original statement

Let \(I\) be a finite nonempty index set, \(M\ge0\), and \(s_i,c_i\in\mathbb R\) with \(|s_i|\le M\) for all \(i\). Define \(v(x)=\max_{i\in I}(s_i x+c_i)-\min_{i\in I}(s_i x+c_i)\). Then \(v\) is convex and piecewise affine, with affine-piece slopes in \([-2M,2M]\). On all of \(\mathbb R\), \(v(x)=\alpha+\beta x+\sum_{j=1}^k w_j(x-t_j)_+\) for a finite \(k\), real coefficients and breakpoints, \(w_j\ge0\), and \(\sum_jw_j\le4M\).

## Source or original work

A. M. Silva derives the hinge representation and weight bound in the replacement paragraph after Lemma 1.

## Definitions and assumptions

The input is a finite nonempty family of real affine functions with a common nonnegative bound on absolute slopes.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix A. Rate for independent spin banks

https://arxiv.org/pdf/2612.41042v1

Paper 6b306a561b01c77386ce034d / 9 / appendix-a-rate

SHA-256: 0c7164f58e350175246b81c53e827ea33c42235d04c1dac3e133b43ec326a20c

Appendix A, p. 10, replacement paragraph after Lemma 1, finite hinge representation

As a function of the variable \(x\) being replaced, the range is a sum of two maxima of affine functions. It is convex and piecewise linear, with slopes bounded in absolute value by twice the largest absolute coupling. It can therefore be written as an affine function plus a nonnegative linear combination of functions \((x-b)_+\). The coefficients sum to the total increase in slope, at most four times the largest absolute coupling.
