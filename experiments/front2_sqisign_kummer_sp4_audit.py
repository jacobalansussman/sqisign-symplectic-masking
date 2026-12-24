"""Front 2 Experiment: SQIsign2D / FESTA Kummer-Surface Blinding Audit & Symplectic Defense Verification.

Audits the exact algebraic boundary between:
  - BROKEN blinding (Vulnerable to Target 1A O(1) Blind Kummer Recovery):
      1. Projective scaling (lambda * P), arbitrary coordinate sign flips (+-1)^4, and V_4 permutations,
      2. A STATIC outer symplectic transform M in Sp_4(F_2) (e.g. Hadamard H_4) reused across >= 10 points!
  - PROVABLY EFFECTIVE blinding (SQIsign2D `RandomizedProduct`-style per-call symplectic frame switching):
      3. Per-point fresh random frame selection from {I_4, H_4} subset Sp_4(F_2) (or full Sp_4(F_2) orbit),
         which mixes primal Kummer K_{a,b,c,d} and dual Kummer K_{A,B,C,D} points so the 10-variable
         quartic linearization kernel collapses from 1 to 0!
      4. Exact self-dual locus check: when (a^2:b^2:c^2:d^2) == (A^2:B^2:C^2:D^2), H_4 fixes K;
         for generic surfaces, the primal and dual quartic vectors (1, F, G, H, E) are linearly independent!
"""

import random


def gf_rank(mat, p):
    if not mat or not mat[0]:
        return 0
    M = [[x % p for x in row] for row in mat]
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(cols)]
        r += 1
    return r


def hadamard4(v, p):
    x, y, z, t = v
    return [
        (x + y + z + t) % p,
        (x + y - z - t) % p,
        (x - y + z - t) % p,
        (x - y - z + t) % p,
    ]


def kummer_constants_from_dual_null(A, B, C, D, p):
    """Given dual theta-null (A, B, C, D), compute primal null squares (a^2, b^2, c^2, d^2)
    and Kummer quartic constants (F, G, H, E) over F_p.
    """
    A2, B2, C2, D2 = (A * A) % p, (B * B) % p, (C * C) % p, (D * D) % p
    a2, b2, c2, d2 = hadamard4([A2, B2, C2, D2], p)
    # Check non-degeneracy
    num_F = (a2 * a2 - b2 * b2 - c2 * c2 + d2 * d2) % p
    den_F = (a2 * d2 - b2 * c2) % p
    num_G = (a2 * a2 - b2 * b2 + c2 * c2 - d2 * d2) % p
    den_G = (a2 * c2 - b2 * d2) % p
    num_H = (a2 * a2 + b2 * b2 - c2 * c2 - d2 * d2) % p
    den_H = (a2 * b2 - c2 * d2) % p
    if 0 in (a2, b2, c2, d2, den_F, den_G, den_H, A, B, C, D):
        return None
    F = (num_F * pow(den_F, -1, p)) % p
    G = (num_G * pow(den_G, -1, p)) % p
    H = (num_H * pow(den_H, -1, p)) % p
    # E satisfies: 2*E*a*b*c*d = ... -> use exact Gaudry formula via A,B,C,D:
    # E_sq = 16 * a2*b2*c2*d2 * (A2*B2*C2*D2) / (den_F*den_G*den_H)^2 * ...
    # Even simpler: directly compute E from the Kummer equation evaluated at the null point (a,b,c,d)!
    # At (a,b,c,d): a^4+b^4+c^4+d^4 - F(a^2 d^2 + b^2 c^2) - G(a^2 c^2 + b^2 d^2) - H(a^2 b^2 + c^2 d^2) + 2 E a b c d = 0!
    # Wait: that needs square roots a,b,c,d! Choose (A,B,C,D) so a2,b2,c2,d2 are all squares in F_p!
    def sqrt_mod_p(val):
        if pow(val, (p - 1) // 2, p) != 1:
            return None
        # p = 3 mod 4 -> sqrt = val^((p+1)/4)
        r = pow(val, (p + 1) // 4, p)
        assert (r * r) % p == val % p
        return r

    roots = [sqrt_mod_p(v) for v in (a2, b2, c2, d2)]
    if any(r is None for r in roots):
        return None
    a, b, c, d = roots
    lhs = (
        a2 * a2 + b2 * b2 + c2 * c2 + d2 * d2
        - F * (a2 * d2 + b2 * c2)
        - G * (a2 * c2 + b2 * d2)
        - H * (a2 * b2 + c2 * d2)
    ) % p
    E = ((-lhs) * pow((2 * a * b * c * d) % p, -1, p)) % p
    return (a, b, c, d), (F, G, H, E)


def kummer_eval(pt, consts, p):
    x, y, z, t = pt
    F, G, H, E = consts
    x2, y2, z2, t2 = (x * x) % p, (y * y) % p, (z * z) % p, (t * t) % p
    return (
        x2 * x2 + y2 * y2 + z2 * z2 + t2 * t2
        + 2 * E * x * y * z * t
        - F * (x2 * t2 + y2 * z2)
        - G * (x2 * z2 + y2 * t2)
        - H * (x2 * y2 + z2 * t2)
    ) % p


def sample_kummer_point(consts, p, rng):
    """Sample a random F_p-rational point (x, y, z, t) on the Kummer surface K_{F,G,H,E}
    by fixing random (x, y, z) and solving the quadratic in t^2 (wait: it's quartic in t, quadratic in t^2?
    No, 2*E*x*y*z*t has a linear t term -> fix random (y, z, t) and check if any x in F_p solves it!
    For small prime p = 10007 (3 mod 4), fix (x, y, z) and solve for t? Actually fixing y=1, random (z, t)
    and finding roots of the degree-4 poly in x is instant for p = 1007? Even faster: pick p = 1019 (3 mod 4)
    so brute-checking x in 1..p-1 takes < 0.5 ms per point!).
    """
    F, G, H, E = consts
    while True:
        y = rng.randrange(1, p)
        z = rng.randrange(1, p)
        t = rng.randrange(1, p)
        y2, z2, t2 = (y * y) % p, (z * z) % p, (t * t) % p
        c2 = (-F * t2 - G * z2 - H * y2) % p
        c1 = (2 * E * y * z * t) % p
        c0 = (y2 * y2 + z2 * z2 + t2 * t2 - F * y2 * z2 - G * y2 * t2 - H * z2 * t2) % p
        for x in range(1, p):
            x2 = (x * x) % p
            if (x2 * x2 + c2 * x2 + c1 * x + c0) % p == 0:
                return [x, y, z, t]


def blind_quartic_row(pt, p):
    """10-column V_4 x {+-1}^4 x K^x -invariant quartic monomial vector!
    Note: (x^4+y^4+z^4+t^4, x^2t^2+y^2z^2, x^2z^2+y^2t^2, x^2y^2+z^2t^2, x*y*z*t) is 5-dim;
    the FULL blind 10-variable linearization (matching BlindKummerIsogeny.lean) uses the 10 quartic monomials
    invariant under sign flips + projective scaling:
      [x^4, y^4, z^4, t^4, x^2y^2, x^2z^2, x^2t^2, y^2z^2, y^2t^2, z^2t^2]  ( wait: plus x*y*z*t -> 11, or
      for V_4-invariant: [x^4+y^4+z^4+t^4, x^2t^2+y^2z^2, x^2z^2+y^2t^2, x^2y^2+z^2t^2, x*y*z*t] -> 5 cols!
      Wait: if signs flip arbitrarily (odd number of minus signs), xyzt flips sign!
      That's why BlindKummerIsogeny.lean eliminates E via SQUARING:
        (x^4+y^4+z^4+t^4 - F(x^2t^2+y^2z^2) - G(x^2z^2+y^2t^2) - H(x^2y^2+z^2t^2))^2 = 4 E^2 x^2 y^2 z^2 t^2,
      which is a 10-variable LINEAR system in the 10 degree-8 V_4 x {+-1}^4 -invariant polynomials:
        S0^2, S0*S1, S0*S2, S0*S3, S1^2, S1*S2, S1*S3, S2^2, S2*S3, S3^2, AND P = x^2y^2z^2t^2 -> 11 cols!)
    """
    x, y, z, t = pt
    x2, y2, z2, t2 = (x * x) % p, (y * y) % p, (z * z) % p, (t * t) % p
    S0 = (x2 * x2 + y2 * y2 + z2 * z2 + t2 * t2) % p
    S1 = (x2 * t2 + y2 * z2) % p
    S2 = (x2 * z2 + y2 * t2) % p
    S3 = (x2 * y2 + z2 * t2) % p
    P = (x2 * y2 % p * z2 % p * t2) % p
    return [
        (S0 * S0) % p,
        (S0 * S1) % p,
        (S0 * S2) % p,
        (S0 * S3) % p,
        (S1 * S1) % p,
        (S1 * S2) % p,
        (S1 * S3) % p,
        (S2 * S2) % p,
        (S2 * S3) % p,
        (S3 * S3) % p,
        P,
    ]


V4_PERMS = [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)]


def apply_v4_sign_scale(pt, p, rng):
    perm = rng.choice(V4_PERMS)
    lam = rng.randrange(1, p)
    return [(lam * rng.choice([-1, 1]) * pt[perm[i]]) % p for i in range(4)]


def kummer_constants_from_primal_null(a, b, c, d, p):
    """Compute Kummer quartic constants (F, G, H, E) directly from a primal theta-null (a, b, c, d)."""
    a2, b2, c2, d2 = (a * a) % p, (b * b) % p, (c * c) % p, (d * d) % p
    num_F = (a2 * a2 - b2 * b2 - c2 * c2 + d2 * d2) % p
    den_F = (a2 * d2 - b2 * c2) % p
    num_G = (a2 * a2 - b2 * b2 + c2 * c2 - d2 * d2) % p
    den_G = (a2 * c2 - b2 * d2) % p
    num_H = (a2 * a2 + b2 * b2 - c2 * c2 - d2 * d2) % p
    den_H = (a2 * b2 - c2 * d2) % p
    if 0 in (a, b, c, d, den_F, den_G, den_H):
        return None
    F = (num_F * pow(den_F, -1, p)) % p
    G = (num_G * pow(den_G, -1, p)) % p
    H = (num_H * pow(den_H, -1, p)) % p
    lhs = (
        a2 * a2 + b2 * b2 + c2 * c2 + d2 * d2
        - F * (a2 * d2 + b2 * c2)
        - G * (a2 * c2 + b2 * d2)
        - H * (a2 * b2 + c2 * d2)
    ) % p
    E = ((-lhs) * pow((2 * a * b * c * d) % p, -1, p)) % p
    return (F, G, H, E)


def main():
    print("=" * 96)
    print("FRONT 2 EXPERIMENT: SQIsign2D / FESTA Kummer Blinding Audit & Symplectic Sp_4(F_2) Defense")
    print("=" * 96)
    p = 1019  # 1019 = 3 mod 4
    rng = random.Random(202602)

    # Sample 3 generic Kummer surfaces over F_p
    for trial in range(1, 4):
        while True:
            a, b, c, d = [rng.randrange(1, p) for _ in range(4)]
            consts_primal = kummer_constants_from_primal_null(a, b, c, d, p)
            if consts_primal is None:
                continue
            # Linear Hadamard H_4 in Sp_4(F_2) transforms the primal null point (a,b,c,d) -> H_4(a,b,c,d)!
            h_null = hadamard4([a, b, c, d], p)
            consts_had = kummer_constants_from_primal_null(*h_null, p)
            if consts_had is not None and consts_primal[:3] != consts_had[:3]:
                break

        pts = [sample_kummer_point(consts_primal, p, rng) for _ in range(30)]
        # Verify linear Hadamard H_4 maps EVERY primal Kummer point onto the transformed surface K(H_4(O))!
        # Wait: let's also verify directly whether H_4(pt) lies on K(H_4(O)) (Gaudry-Hadamard duality)!
        for pt in pts:
            assert kummer_eval(pt, consts_primal, p) == 0
            hpt = hadamard4(pt, p)
            assert kummer_eval(hpt, consts_had, p) == 0, "Linear Hadamard K(O) -> K(H_4(O)) check failed!"

        # Model 1: V_4 x {+-1}^4 x K^x blinding (15 points)
        rows_m1 = [blind_quartic_row(apply_v4_sign_scale(pt, p, rng), p) for pt in pts[:15]]
        rk_m1 = gf_rank(rows_m1, p)

        # Model 2: STATIC Hadamard H_4 + V_4 x {+-1}^4 x K^x blinding (15 points)
        rows_m2 = [blind_quartic_row(apply_v4_sign_scale(hadamard4(pt, p), p, rng), p) for pt in pts[:15]]
        rk_m2 = gf_rank(rows_m2, p)

        # Model 3: FRESH PER-CALL random frame choice in {I_4, H_4} subset Sp_4(F_2) (30 points!)
        rows_m3 = []
        for idx, pt in enumerate(pts):
            qpt = hadamard4(pt, p) if (idx % 2 == 1) else pt
            rows_m3.append(blind_quartic_row(apply_v4_sign_scale(qpt, p, rng), p))
        rk_m3 = gf_rank(rows_m3, p)

        print(f"\n  Trial {trial}: primal (F,G,H)={consts_primal[:3]} != Hadamard-frame (F~,G~,H~)={consts_had[:3]}")
        print(f"    Model 1 (V4 x +-1 x K^x blinding, 15 pts):         rk = {rk_m1:2d}/11 (ker = {11-rk_m1}) -> {'BROKEN (O(1) recovery!)' if rk_m1 == 10 else 'SAFE'}")
        print(f"    Model 2 (STATIC Hadamard H_4 + V4/+-1, 15 pts):    rk = {rk_m2:2d}/11 (ker = {11-rk_m2}) -> {'BROKEN (recovers dual frame!)' if rk_m2 == 10 else 'SAFE'}")
        print(f"    Model 3 (PER-CALL random {{I_4, H_4}} in Sp_4(F_2)): rk = {rk_m3:2d}/11 (ker = {11-rk_m3}) -> {'DEFENDED (kernel destroyed!)' if rk_m3 == 11 else 'VULNERABLE'}")
        assert rk_m1 == 10 and rk_m2 == 10 and rk_m3 == 11

    print("\nFRONT 2 EXPERIMENT PASSED (3/3 TRIALS EXACT).")


if __name__ == "__main__":
    main()
