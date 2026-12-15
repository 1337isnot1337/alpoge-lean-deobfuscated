/- Reading edition
Shows that shared or suitably linked certificates imply isomorphism and converts a
comparison bound into a bound of the form 4 raised to H(n,q²).
-/

import P.Periods.T.ThetaGraphLinearLiftUniqueness
import P.Periods.G.GaloisEquivarianceOfPeriodForms
import P.Periods.P.PeriodIntertwinersAndGraphEquations
import P.Periods.A.AbelianVarietiesFromThetaCertificates
import P.Periods.C.CertificatePointCorrespondences
import P.Periods.T.TorsionGraphsAndCertificateCompatibility

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois

theorem ThetaCertificate.PresentsVariety.isomorphic_of_equivariant_period_equiv {K : ComplexSubfield} {g k m : ℕ} {c : ThetaCertificate g k m} {A B : AbelianVariety3 K}
    (h : c.PresentsVariety A) (h' : c.PresentsVariety B) : Isomorphic2 A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  isomorphic_of_same_chart_points a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem isomorphic_of_linked_certificates : CorrespondenceImpliesIsomorphic := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' hCertificate2 hLink3 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := hCertificate2.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_embedded_cover_of_isStandard hCertificate2 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_embedded_cover_of_isStandard hLink3 he
  obtain ⟨U, u, u'⟩ := (link.certificate_correspondence_image v hCertificate2.dvd t t').exists_differential_equiv_rat (by
    convert link.symm.certificate_correspondence_image v' hCertificate2.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.of_isomorphic (s.isomorphic_of_equivariant_period_equiv s' u u')).of_isomorphic (a.isomorphic_of_equivariant_period_equiv a₀)).isomorphic_of_equivariant_period_equiv b

theorem PolarizationComparisonBound.comparison_bound_of_power_bound {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : PolarizationComparisonBound β H) :
    IsomorphicImpliesCorrespondence β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg hDegBound hg good v v' hCertificate2 hLink3 a b iso
  obtain ⟨e, -, -, he, -⟩ := hCertificate2.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_embedded_cover_of_isStandard hCertificate2 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_embedded_cover_of_isStandard hLink3 he
  obtain ⟨χ, hχ⟩ := exists_cyclotomic_character K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.exists_period_normal_form Y.cover hN map
  obtain ⟨T', E', hCover, hMap⟩ := F'.exists_period_normal_form Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, hTail⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), hDegBound⟩ (fun w D lt => (a₀.isomorphic_of_equivariant_period_equiv a).good_reduction_of_isomorphic (good.2 w D lt)) B₀ F' χ E E' hχ hE hMap
    (s.law_preserves_form map form hχ) (s'.law_preserves_form map' hCover hχ)
    (((b.of_isomorphic iso).of_isomorphic (a₀.isomorphic_of_equivariant_period_equiv a)).isomorphic_of_equivariant_period_equiv b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (symplecticIndex g) (symplecticIndex g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (symplecticIndex g) (symplecticIndex g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.compatible_map_of_intertwiner s' hN hN' map map' form hCover linear conjugate hU
  have u' := s'.compatible_map_of_intertwiner s hN' hN map' map hCover form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine ThetaCertificate.compatible_of_linear_equiv v v' (((dvd_mul_right q q).mul_right _).trans hCertificate2.dvd) t t' u u'
    (u.exists_graph_equations_of_psd_bound hN map form hCover hE hMap.alternating hU small)
    (u'.exists_graph_equations_of_psd_bound hN' map' hCover form hMap hE.alternating hU' ?_)
  convert hTail.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end PeriodLatticeRealization
