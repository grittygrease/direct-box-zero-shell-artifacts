# Direct-Box Core Foundations (`paper25_cores`)

Isolated Lean `v4.36.0` and Mathlib4 `v4.36.0` library providing wrapper-free foundations for general-`a` Walsh-Hadamard analysis and 4D quaternion orthogonal matrices.

## Zero-Wrapper Verification Rules

1. **No cancellation wrappers:** no hypothesis bundles asserting the target identity directly.
2. **No ignored-hypothesis theorems:** no unused `_h : Prop` premise bundles returning literal constants.
3. **No fixed-dimension shortcuts:** general statements quantify over arbitrary `a : Nat` or ring/modulus types rather than small constants.
4. **Standard Mathlib4 objects:** uses `Matrix`, `MvPolynomial.pderiv`, `Polynomial`, `ZMod`, `Nat.sum_four_squares`, and `IsGalois`.
5. **Standard axiom footprint:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, depending only on `[Classical.choice, Quot.sound, propext]`.

## Included Modules

| Module | Scope |
| --- | --- |
| `Paper25Cores/WalshFoundation.lean` | General-`a` (`Fin a -> Bool` over any `CommRing R`) character orthogonality, involution `W^2 = 2^a I`, Plancherel identity, XOR-convolution diagonalization, and `H_a H_a^T = 2^a I`. |
| `Paper25Cores/FourSquareOrth.lean` | Hamilton/Lipschitz `quatMat` right and left orthogonality (`M M^T = l I_4`), multiplicativity, `det = N^2`, `det = +-l^2` converse, and existence over `Z` and `ZMod p` for every `l : Nat` via `Nat.sum_four_squares`. |

## Companion Package

See `../db_sp2s_clean/` for the 11-module `Sp_{2s}(R)` and Tate/Velu formalization covering the `5x5` Tate-curve Hensel Jacobian, block Schur-complement LDU, and nested ellipsoid coordinate bounds.
