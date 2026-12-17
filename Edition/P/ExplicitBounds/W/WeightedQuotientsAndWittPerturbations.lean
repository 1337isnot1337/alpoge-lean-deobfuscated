/- Reading edition
Defines `monomialWeight2` and the ideal `weightAboveIdeal p m κ S w` spanned by
monomials of weight above `w`. `mem_weight_above_ideal_iff` characterizes its
members by support weights, `coeff_eq_zero_of_mem_weight_ideal` gives the
resulting coefficient vanishing, and `pow_mem_weight_ideal_of_constant_coeff_zero`
puts `P ^ (w + 1)` in the ideal when `constantCoeff P = 0`. The weight lower
bound `RationalPairAbove` is closed under multiplication and powers, and
`coeff_mul_of_weight_eq_lower_bound` extracts the lowest-weight coefficient of
a product. In the quotient by `weightAboveIdeal`, elements with nonzero
constant coefficient are units
(`is_unit_quotient_mk_of_constant_coeff_ne_zero`), which yields the coefficient
identity `leading_coeff_eq_of_quotient_mul_eq`. The module then constructs the
Witt perturbation `affineWittForm`, its zeroth-coordinate linear form
`zerothCoordLinearForm`, the truncated geometric series `scaledGeometricSum`,
and the family `affineInverseFamily`, and proves compatibility with ring maps
(`map_affine_witt_form`, `map_affine_inverse_family`), with truncation
(`affine_witt_form_truncation_congr`, `coeff_agree_iff_truncate_eq`), and with
evaluation (`ev_affine_inverse_family_congr`, `ev_map_algHom`), plus the
coefficient-zero formula `affine_witt_form_coeff_zero`.
Warning: `leading_coeff_eq_of_quotient_mul_eq` does not prove equality of
leading coefficients; it proves
`constantCoeff a * F.coeff I = constantCoeff b * G.coeff I`, and `G` has no
weight lower-bound hypothesis, so `G.coeff I` is not shown to be a leading
coefficient.
Warning: `affineInverseFamily` is not proved to invert anything in this
module; it is a family of affine Witt forms together with a Teichmüller lift
of `scaledGeometricSum`.
Warning: `map_ev_wittVariables` involves no evaluation; it states that
`WittVector.map (MvPolynomial.map f)` sends `wittVariables p dep S k` to
`wittVariables p dep S' k`.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section RationalPairAbove
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma RationalPairAbove.mul {a b : ℕ} {P P' : CoordPolynomial S fun _ : κ => m + 1} (hP : RationalPairAbove p m a P)
    (hP' : RationalPairAbove p m b P') : RationalPairAbove p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma RationalPairAbove.pow {a : ℕ} {P : CoordPolynomial S fun _ : κ => m + 1} (hP : RationalPairAbove p m a P) (n : ℕ) :
    RationalPairAbove p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end RationalPairAbove

namespace rescaledCoefficientRepresentation

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def monomialWeight2 (p : ℕ) (m : ℕ) {κ : Type} (a : WittMultiIndex fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : CoordIndex fun _ : κ => m + 1 => perturbationWeight p m v.1.2) a

def weightAboveIdeal (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (CoordPolynomial S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < monomialWeight2 p m a})

lemma perturbationWeight_pos (v : CoordIndex fun _ : κ => m + 1) : 0 < perturbationWeight p m v.1.2 := by
  have hWitness := v.2
  unfold perturbationWeight
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at hWitness; omega)

lemma monomial_weight_pos_of_ne_zero {a : WittMultiIndex fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < monomialWeight2 p m a := by
  obtain ⟨v, hWitness⟩ := Finsupp.ne_iff.mp ha
  unfold monomialWeight2
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • perturbationWeight p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hWitness))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hWitness) (perturbationWeight_pos v)

omit [Fact p.Prime] in
lemma mem_weight_above_ideal_iff {w : ℕ} {P : CoordPolynomial S fun _ : κ => m + 1} :
    P ∈ weightAboveIdeal p m κ S w ↔ ∀ a ∈ P.support, w < monomialWeight2 p m a := by
  unfold weightAboveIdeal
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold monomialWeight2
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_eq_zero_of_mem_weight_ideal {w : ℕ} {P : CoordPolynomial S fun _ : κ => m + 1}
    (hP : P ∈ weightAboveIdeal p m κ S w) {I : WittMultiIndex fun _ : κ => m + 1} (hI : monomialWeight2 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_weight_above_ideal_iff.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma rationalPairAbove_one_of_constant_coeff_zero {P : CoordPolynomial S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    RationalPairAbove p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact monomial_weight_pos_of_ne_zero this

lemma pow_mem_weight_ideal_of_constant_coeff_zero {P : CoordPolynomial S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ weightAboveIdeal p m κ S w := by
  rw [mem_weight_above_ideal_iff]
  intro a ha
  have := (rationalPairAbove_one_of_constant_coeff_zero (p := p) (m := m) hP).pow (w + 1) a ha
  unfold monomialWeight2
  omega

lemma coeff_mul_of_weight_eq_lower_bound {w : ℕ} {F : CoordPolynomial S fun _ : κ => m + 1} (hF : RationalPairAbove p m w F)
    (c : CoordPolynomial S fun _ : κ => m + 1) {I : WittMultiIndex fun _ : κ => m + 1} (hI : monomialWeight2 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab hPair
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact hPair (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := monomial_weight_pos_of_ne_zero (p := p) (m := m) hα
      have h3 : monomialWeight2 p m I = monomialWeight2 p m α + monomialWeight2 p m β := by
        rw [← hab]; unfold monomialWeight2; rw [map_add]
      unfold monomialWeight2 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma is_unit_quotient_mk_of_constant_coeff_ne_zero {w : ℕ} {b : CoordPolynomial Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (weightAboveIdeal p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (weightAboveIdeal p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (weightAboveIdeal p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem_weight_ideal_of_constant_coeff_zero (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma leading_coeff_eq_of_quotient_mul_eq {w : ℕ} {F G a b : CoordPolynomial Ω fun _ : κ => m + 1} (hF : RationalPairAbove p m w F)
    (h : Ideal.Quotient.mk (weightAboveIdeal p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (weightAboveIdeal p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : WittMultiIndex fun _ : κ => m + 1} (hI : monomialWeight2 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (weightAboveIdeal p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, hWitness⟩ := (is_unit_quotient_mk_of_constant_coeff_ne_zero (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, hWitness]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_eq_zero_of_mem_weight_ideal (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_eq_zero_of_mem_weight_ideal (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [monomialWeight2])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeff_mul_of_weight_eq_lower_bound hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma coeff_agree_iff_truncate_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    Construction6.coeffsAgreeBelow n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma ev_eq_of_truncate_eq {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : CoordinateFamily p ι S} (h : ∀ l, Construction6.coeffsAgreeBelow (m + 1) (x l) (x' l)) (Q : CoordPolynomial K
        fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma ev_map_algHom {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    f (ev K dep x Q) = ev K dep (CoordinateFamily.map f.toRingHom x) Q := by
  unfold ev CoordinateFamily.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def affineWittForm (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (CoordPolynomial S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * wittVariables p (fun _ : μ => m + 1) S k

def zerothCoordLinearForm (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    CoordPolynomial S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := CoordIndex fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma constant_coeff_zeroth_coord_linear_form (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (zerothCoordLinearForm m c) = 0 := by
  unfold zerothCoordLinearForm
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def scaledGeometricSum (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    CoordPolynomial S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-zerothCoordLinearForm m c) ^ i

lemma map_zeroth_coord_linear_form (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (zerothCoordLinearForm m c) = zerothCoordLinearForm m (f ∘ c) := by
  simp only [zerothCoordLinearForm, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma map_scaled_geometric_sum (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (scaledGeometricSum m w t c) = scaledGeometricSum m w (f t) (f ∘ c) := by
  unfold scaledGeometricSum
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, map_zeroth_coord_linear_form]

variable (p) in
def affineInverseFamily (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    CoordinateFamily p (Option ι ⊕ ι) (CoordPolynomial S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (affineWittForm m u (y none))
      fun l => affineWittForm m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (scaledGeometricSum m w (t l) (y (some l)))

lemma map_ev_wittVariables {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (wittVariables p dep S k) = wittVariables p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma map_affine_witt_form (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (affineWittForm m a c) = affineWittForm m (WittVector.map f a) (f ∘ c) := by
  unfold affineWittForm
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, map_ev_wittVariables, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma map_affine_inverse_family (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    CoordinateFamily.map (MvPolynomial.map f) (affineInverseFamily p m w u u' t y) =
      affineInverseFamily p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [CoordinateFamily.map, affineInverseFamily, map_affine_witt_form]; rfl
  · simp [CoordinateFamily.map, affineInverseFamily, map_affine_witt_form, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, map_scaled_geometric_sum]
    rfl

lemma affine_witt_form_truncation_congr (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : Construction6.coeffsAgreeBelow (m + 1) a a') (c : μ → S) : Construction6.coeffsAgreeBelow (m + 1) (affineWittForm m a c)
        (affineWittForm m a' c) := by
  have hC : Construction6.coeffsAgreeBelow (m + 1) (WittVector.map (C : S →+* CoordPolynomial S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [coeff_agree_iff_truncate_eq] at hC ⊢
  unfold affineWittForm
  rw [map_add, map_add, hC]

lemma ev_affine_inverse_family_congr {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : Construction6.coeffsAgreeBelow (m + 1) u v)
    (hu' : ∀ l, Construction6.coeffsAgreeBelow (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0)
        (t : ι → S)
    (y : Option ι → μ → S) (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (affineInverseFamily p m w u u' t y) R = ev K _ (affineInverseFamily p m w v v' t y) R := by
  apply ev_eq_of_truncate_eq
  rintro ((_ | l) | l)
  · exact affine_witt_form_truncation_congr m hu _
  · simp only [affineInverseFamily, Sum.elim_inl, Option.elim, h0]
    exact affine_witt_form_truncation_congr m (hu' l) _
  · exact fun _ _ => rfl

lemma affine_witt_form_coeff_zero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (affineWittForm m a c).coeff 0 = C (a.coeff 0) + zerothCoordLinearForm m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : affineWittForm m a c = affineWittForm m a c)
  simp only [affineWittForm, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, wittVariables, zerothCoordLinearForm]

end Witt

end rescaledCoefficientRepresentation

end ArithBounds.ProjectiveEstimates.OrderedLevels
