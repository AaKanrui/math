# Extending the Fourier pair in dimension 14

[日本語](solution.ja.md) · [Proof](fourier14.md) · [Reproduce](Verification.md)

How many mutually unbiased bases can contain the coordinate basis and the ordinary Fourier basis? Two bases are mutually unbiased when a state from one gives all outcomes with equal probability in the other.

In dimension 14 there are **43,100** ways to choose a third basis, counting bases as unordered sets of rays and holding the first two bases fixed. None admits even one ray unbiased to all three. More generally, if at least two nonempty additional sets are used, with orthogonality within each set and unbiasedness between sets, **seven additional rays in total is the sharp limit**. Two sets can have any positive sizes with sum at most seven. Three sets can have any positive sizes bounded, after sorting, by `(3, 3, 1)`. Four additional nonempty sets are impossible.

The proof first counts the solutions of a complex polynomial system, then uses that count to certify that a finite list of candidates is complete. Exact inner-product checks give the upper bounds; explicit examples attain them. See [the cyclic-root count](cyclic14.md), [the seven-ray theorem](fourier14.md), [the exact configuration counts](profiles14.md), and [the third-basis census](bases14.md).

This is an AI-generated, computer-assisted research note. It concerns a particular pair of bases, not the unrestricted four-basis question in dimension 14. The result has not been peer reviewed or formalized in Lean.
