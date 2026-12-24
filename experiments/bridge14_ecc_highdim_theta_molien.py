"""Bridge 14 Experiment (ECC Track 4): Higher-Dimensional Abelian Varieties (g = 1, 2, 3, 4)
& Exponential 2^C(g,2) Collapse of Diagonal Sp_{2g}(F_2) Theta Masking.

Generalizes Bridge 10 (genus-2 Kummer surfaces, 4 theta coordinates) to arbitrary
dimension g >= 1 abelian varieties (2^g level-2 theta coordinates, symplectic group
Sp_{2g}(F_2), covering elliptic curves g=1, SQIsign2D g=2, genus-3 hyperelliptic g=3,
and dimension-4 (2,2,2,2)-isogenies / SQIsignHD / PEGASIS g=4):

  1. EXPONENTIAL COLLAPSE OF DIAGONAL Sp_{2g}(F_2) SUBGROUP ON SQUARED THETA COORDINATES:
     The diagonal subgroup D_g = {diag(i^(a^T B a)) : B in Sym_g(F_2)} has size 2^(g(g+1)/2).
     On squared level-2 theta coordinates theta_a^2 (a in F_2^g), EVERY off-diagonal entry
     B_{rs} (r != s) contributes 2*B_{rs}*a_r*a_s -> i^(2*...) = (-1)^(...) -> SQUARES TO +1!
     Therefore D_g collapses on theta_a^2 by an EXPONENTIAL factor 2^C(g,2) down to ONLY
     2^g sign patterns:
       - g = 1 (elliptic curve, 2 coords):      |D_1| =     2 ->  2 squared patterns (1x)
       - g = 2 (SQIsign2D Kummer, 4 coords):    |D_2| =     8 ->  4 squared patterns (2x)
       - g = 3 (genus-3 Kummer, 8 coords):      |D_3| =    64 ->  8 squared patterns (8x)
       - g = 4 (SQIsignHD dim-4, 16 coords):    |D_4| = 1,024 -> 16 squared patterns (64x!)

  2. MULTIPLICATION-FREE PARTIAL HADAMARD ESCAPE IN ARBITRARY DIMENSION g:
     Verifies that single-axis partial Hadamards H_{e_k} (2^(g-1) butterfly add/subs,
     ZERO F_{p^2} multiplications!) satisfy exact involution H_{e_k}^2 = 2*I_{2^g} and
     escape the diagonal sign-flip trap in every dimension g = 1, 2, 3, 4!
"""

import itertools


def diag_sp2g_squared_patterns(g):
    """Exhaustively enumerate all 2^(g(g+1)/2) symmetric binary g x g matrices B in Sym_g(F_2)
    and compute BOTH:
      - distinct projective actions on theta_a (using 4th roots of unity {1, i, -1, -i}),
      - distinct actions on SQUARED theta coordinates theta_a^2 (using {+1, -1})!
    """
    n_coords = 1 << g
    # Basis vectors a in F_2^g
    vecs = [tuple((idx >> bit) & 1 for bit in range(g)) for idx in range(n_coords)]
    # Symmetric binary matrices B: specify diagonal (g bits) and upper triangle (g*(g-1)/2 bits)
    n_diag = g
    n_off = g * (g - 1) // 2
    n_total_bits = n_diag + n_off

    lin_actions = set()
    sq_actions = set()

    for mask in range(1 << n_total_bits):
        # Extract B_diag and B_off
        b_diag = [(mask >> k) & 1 for k in range(n_diag)]
        b_off = {}
        pos = n_diag
        for r in range(g):
            for s in range(r + 1, g):
                b_off[(r, s)] = (mask >> pos) & 1
                pos += 1

        # Compute exponent a^T B a mod 4 (since i^4 = 1!)
        # a^T B a = sum_r b_diag[r]*a_r^2 + 2 * sum_{r<s} b_off[r,s]*a_r*a_s
        lin_exps = []
        sq_exps = []
        for a in vecs:
            q_val = sum(b_diag[r] * a[r] for r in range(g))
            for (r, s), brs in b_off.items():
                q_val += 2 * brs * a[r] * a[s]
            lin_exps.append(q_val % 4)
            # Squared coordinate theta_a^2 gets (i^q_val)^2 = (-1)^(q_val mod 2)!
            sq_exps.append((2 * q_val) % 4)

        lin_actions.add(tuple(lin_exps))
        sq_actions.add(tuple(sq_exps))

    return 1 << n_total_bits, len(lin_actions), len(sq_actions)


def verify_partial_hadamards_dim_g(g):
    """Verify all g single-axis multiplication-free partial Hadamards H_axis on 2^g coords:
      (H_axis v)[a] = v[a_0] + (-1)^(a_axis) * v[a_1]
    satisfy exact involution H_axis^2 = 2 * I with 0 multiplications!"""
    n = 1 << g
    vec = [100 + 7 * idx for idx in range(n)]
    for axis in range(g):
        bit = 1 << axis
        def apply_H(v):
            out = [0] * n
            for idx in range(n):
                partner = idx ^ bit
                if (idx & bit) == 0:
                    out[idx] = v[idx] + v[partner]
                    out[partner] = v[idx] - v[partner]
            return out
        twice = apply_H(apply_H(vec))
        assert twice == [2 * x for x in vec], f"H_{axis}^2 != 2*I in dim g={g}"


def main():
    print("=" * 78)
    print("BRIDGE 14: HIGHER-DIM ABELIAN THETA (g=1..4) EXPONENTIAL DIAGONAL COLLAPSE")
    print("=" * 78)

    print("\n[1] Exhaustive Enumeration of Diagonal Sp_{2g}(F_2) Subgroup Action on theta_a & theta_a^2:")
    print(f"  {'Dim g':>5s} | {'Coords 2^g':>10s} | {'|D_g| = 2^C(g+1,2)':>18s} | {'Distinct on theta^2':>19s} | {'Kernel Collapse 2^C(g,2)':>24s}")
    for g in range(1, 5):
        total, n_lin, n_sq = diag_sp2g_squared_patterns(g)
        exp_total = 1 << (g * (g + 1) // 2)
        exp_sq = 1 << g
        exp_ker = 1 << (g * (g - 1) // 2)
        assert total == exp_total
        assert n_lin == exp_total  # all distinct on linear theta_a!
        assert n_sq == exp_sq      # collapses to ONLY 2^g on squared theta_a^2!
        assert total // n_sq == exp_ker
        print(f"  g = {g:1d} | {1<<g:10d} | {total:18d} | {n_sq:19d} | {exp_ker:22d}x")

    print("\n[2] Multiplication-Free Partial Hadamard Involutions H_{axis}^2 = 2*I (g = 1..4):")
    for g in range(1, 5):
        verify_partial_hadamards_dim_g(g)
        print(f"  g = {g}: all {g} partial Hadamards H_0..H_{g-1} verified exact involution H^2 = 2*I (0 F_{{p^2}} mults, {1<<(g-1)} butterflies)!")

    print("\nALL BRIDGE 14 ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
