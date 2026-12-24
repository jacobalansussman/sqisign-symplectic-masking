module

public import SQIsignMasking.BlindKummerIsogeny
public import SQIsignMasking.KummerSymplecticDefense
public import SQIsignMasking.SQIsignSp4Masking
public import SQIsignMasking.SQIsignHD4DMasking

@[expose] public section

namespace SQIsignMasking


theorem kummer_hadamard_duality_exact {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s0 s1 s2 s3 : K)
    (hdF : s0 * s1 - s2 * s3 ≠ 0)
    (hdG : s0 * s2 - s1 * s3 ≠ 0)
    (hdH : s0 * s3 - s1 * s2 ≠ 0) :
    let A := s0 + s1 + s2 + s3
    let B := s0 - s1 + s2 - s3
    let C := s0 + s1 - s2 - s3
    let D := s0 - s1 - s2 + s3
    (s0 ^ 2 + s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (s0 * s1 - s2 * s3) = 2 * (A * C + B * D) / (A * C - B * D) ∧
    (s0 ^ 2 - s1 ^ 2 + s2 ^ 2 - s3 ^ 2) / (s0 * s2 - s1 * s3) = 2 * (A * B + C * D) / (A * B - C * D) ∧
    (s0 ^ 2 - s1 ^ 2 - s2 ^ 2 + s3 ^ 2) / (s0 * s3 - s1 * s2) = 2 * (A * D + B * C) / (A * D - B * C) :=
  PQCATG.BlindKummerIsogeny.kummer_hadamard_duality_exact h2 s0 s1 s2 s3 hdF hdG hdH

theorem blind_kummer_recovers_dual_theta_null_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A B C D F G H : K)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hAC : A * C - B * D ≠ 0) (hAB : A * B - C * D ≠ 0) (hAD : A * D - B * C ≠ 0)
    (hF : F = 2 * (A * C + B * D) / (A * C - B * D))
    (hG : G = 2 * (A * B + C * D) / (A * B - C * D))
    (hH : H = 2 * (A * D + B * C) / (A * D - B * C)) :
    (G - 2 ≠ 0 ∧ F - 2 ≠ 0 ∧ H + 2 ≠ 0) ∧
    A ^ 2 / D ^ 2 = ((G + 2) * (F + 2)) / ((G - 2) * (F - 2)) ∧
    B ^ 2 / D ^ 2 = ((G + 2) * (H - 2)) / ((G - 2) * (H + 2)) ∧
    C ^ 2 / D ^ 2 = ((F + 2) * (H - 2)) / ((F - 2) * (H + 2)) :=
  PQCATG.BlindKummerIsogeny.blind_kummer_recovers_dual_theta_null_sq h2 A B C D F G H hA hB hC hD hAC hAB hAD hF hG hH

theorem gaudry_kummer_E_dual_identity {R : Type*} [CommRing R] (s0 s1 s2 s3 : R) :
    let dF := s0 * s1 - s2 * s3
    let dG := s0 * s2 - s1 * s3
    let dH := s0 * s3 - s1 * s2
    let A := s0 + s1 + s2 + s3
    let B := s0 - s1 + s2 - s3
    let C := s0 + s1 - s2 - s3
    let D := s0 - s1 - s2 + s3
    (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2) * dF * dG * dH
      - (s0 ^ 2 + s1 ^ 2 - s2 ^ 2 - s3 ^ 2) * (s0 * s1 + s2 * s3) * dG * dH
      - (s0 ^ 2 - s1 ^ 2 + s2 ^ 2 - s3 ^ 2) * (s0 * s2 + s1 * s3) * dF * dH
      - (s0 ^ 2 - s1 ^ 2 - s2 ^ 2 + s3 ^ 2) * (s0 * s3 + s1 * s2) * dF * dG
    = -2 * s0 * s1 * s2 * s3 * A * B * C * D :=
  PQCATG.BlindKummerIsogeny.gaudry_kummer_E_dual_identity s0 s1 s2 s3

theorem universal_p3_kummer_syzygy_S4_inline {R : Type*} [CommRing R] (x y z t : R) :
    let P0 := x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4
    let P1 := x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2
    let P2 := x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2
    let P3 := x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2
    let P4 := x * y * z * t
    16 * P4 ^ 4
      - 4 * (P1 ^ 2 + P2 ^ 2 + P3 ^ 2) * P4 ^ 2
      + (P1 ^ 2 * P2 ^ 2 + P1 ^ 2 * P3 ^ 2 + P2 ^ 2 * P3 ^ 2)
      - P0 * P1 * P2 * P3
      + P0 ^ 2 * P4 ^ 2 = 0 :=
  PQCATG.SQIsignSp4Masking.universal_p3_kummer_syzygy_S4 x y z t

theorem diag_sp4_double_collapse_69_lt_128 :
    Nat.choose 12 4 = 495 ∧
    Nat.choose 8 4 + Nat.choose 6 2 = 85 ∧
    Nat.choose 6 4 + 1 = 16 ∧
    (Nat.choose 8 4 + Nat.choose 6 2) - (Nat.choose 6 4 + 1) = 69 ∧
    68 < 69 ∧ 69 < 128 ∧ 128 < Nat.choose 12 4 :=
  PQCATG.SQIsignSp4Masking.diag_sp4_double_collapse_69_lt_128

theorem sp8_diag_order_1024_collapses_to_16 :
    2 ^ (4 * 5 / 2) = 1024 ∧
    2 ^ 4 = 16 ∧
    2 ^ (4 * 3 / 2) = 64 ∧
    1024 = 16 * 64 :=
  PQCATG.SQIsignHD4DMasking.sp8_diag_order_1024_collapses_to_16

theorem sqisignhd_4d_kframe_union_thresholds :
    Nat.choose 9 5 = 126 ∧
    126 < 128 ∧
    Nat.choose 10 5 = 252 ∧
    128 < 252 ∧
    Nat.choose 21 5 = 20349 :=
  PQCATG.SQIsignHD4DMasking.sqisignhd_4d_kframe_union_thresholds

end SQIsignMasking

end
