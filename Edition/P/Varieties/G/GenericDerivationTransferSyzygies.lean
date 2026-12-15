/- Reading edition
Builds an explicit syzygy matrix encoding derivation transfer relations, computes its row
products, and shows nonexistence of transfer coefficients holds generically after
specialization, given imported structural axioms.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2.DerivationTransferSyzygies
variable {N p : ℕ} {A J : Type} [CommRing A]

def transferSyzygyMatrix (e : ℕ) (G : J → Poly2 N A) (ξ : Fin p → J → Poly2 N A) :
    (Fin N × Fin N × Fin N) ⊕ (J × Fin N) → Fin p ⊕ (Fin N × Fin N) → Poly2 N A
  | .inl _, .inl _ => 0
  | .inl a, .inr b => (if b = (a.1, a.2.1) then X a.2.2 ^ e else 0) - (if b = (a.1, a.2.2) then X a.2.1 ^ e else 0)
  | .inr a, .inl s => -(X a.2 ^ e * ξ s a.1)
  | .inr a, .inr b => if b.2 = a.2 then pderiv b.1 (G a.1) else 0

section
variable (e : ℕ) (G : J → Poly2 N A) (ξ : Fin p → J → Poly2 N A)

theorem map_transferSyzygyMatrix {B : Type} [CommRing B] (φ : A →+* B) (a : (Fin N × Fin N × Fin N) ⊕ (J × Fin N))
    (b : Fin p ⊕ (Fin N × Fin N)) : map φ (transferSyzygyMatrix e G ξ a b) = transferSyzygyMatrix e (quarterMin φ G) (fun s => quarterMin φ (ξ s)) a b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [transferSyzygyMatrix, quarterMin, apply_ite (map φ), pderiv_map]

theorem syzygy_matrix_inl_row_sum (g : Fin p ⊕ (Fin N × Fin N) → Poly2 N A) (i m m' : Fin N) :
    ∑ b, transferSyzygyMatrix e G ξ (.inl (i, m, m')) b * g b = X m' ^ e * g (.inr (i, m)) - X m ^ e * g (.inr (i, m')) := by
  simp only [transferSyzygyMatrix, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib, ite_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem syzygy_matrix_inr_row_sum (g : Fin p ⊕ (Fin N × Fin N) → Poly2 N A) (v : Fin p → A) (h : ∀ s, g (.inl s) = C (v s)) (j : J) (m : Fin N) :
    ∑ b, transferSyzygyMatrix e G ξ (.inr (j, m)) b * g b = ∑ i, pderiv i (G j) * g (.inr (i, m)) - X m ^ e * (∑ s, v s • ξ s) j := by
  simp only [transferSyzygyMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, h, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)
end

theorem const {f : Poly2 N A} (h : f.IsHomogeneous 0) : ∃ a, f = C a :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)⟩

theorem hom {d e : ℕ} {F f : Poly2 N A} (h : F.IsHomogeneous d) (h' : f.IsHomogeneous (e + 1)) (i : Fin N) :
    (pderiv i F * f).IsHomogeneous (e + d) := by
  rcases d with _ | d
  · obtain ⟨a, rfl⟩ := const h
    rw [pderiv_C, zero_mul]
    exact isHomogeneous_zero _ _ _
  · have := (h.pderiv (i := i)).mul h'
    rwa [show d + 1 - 1 + (e + 1) = e + (d + 1) by omega] at this

theorem exists_homogeneous_derivation_lift (satLaws2 : SaturationLaws) {L : Type} [Field L] {d e₀ : ℕ} {G η : J → Poly2 N L} (hG : ∀ j, (G j).IsHomogeneous d)
    (hη : ∀ j, (η j).IsHomogeneous d) (reg : IsRegularFrom e₀ (gen G)) (h : IsLocalRepresentative G η) :
    ∃ f : Fin N → Fin N → Poly2 N L, (∀ i m, (f i m).IsHomogeneous (e₀ + 1)) ∧
      (∀ i m m', X m' ^ e₀ * f i m - X m ^ e₀ * f i m' ∈ gen G) ∧
      ∀ j m, ∑ i, pderiv i (G j) * f i m - X m ^ e₀ * η j ∈ gen G := by
  obtain ⟨e, g, g1, g2, hgSpec⟩ := h
  obtain ⟨-, s2, -⟩ := satLaws2 N L (gen G)
  have a : ∀ i m, ∃ f : Poly2 N L, f.IsHomogeneous (e₀ + 1) ∧ ∀ l, X m ^ e₀ * g i l - X l ^ e * f ∈ hom_isSaturated (gen G) := fun i m => by
    refine (reg (e₀ + 1) (Nat.le_succ _)).2 e (fun l => X m ^ e₀ * g i l) (fun l => ?_) fun l l' => ?_
    · have := (isHomogeneous_X_pow m e₀).mul (g1 i l)
      rwa [show e₀ + (e + 1) = e + (e₀ + 1) by omega] at this
    · have := (hom_isSaturated (gen G)).mul_mem_left (X m ^ e₀) (g2 i l l')
      rwa [mul_sub, mul_left_comm, mul_left_comm (X m ^ e₀)] at this
  choose f f1 f2 using a
  have b : ∀ k, ∀ w : Poly2 N L, w.IsHomogeneous (e₀ + k) → (∀ l, X l ^ e * w ∈ hom_isSaturated (gen G)) → w ∈ gen G := fun k w h1 h2 =>
    (reg _ (Nat.le_add_right _ k)).1 w h1 (s2.le (show IsSaturated2 (hom_isSaturated (gen G)) w from fun l => ⟨e, h2 l⟩))
  refine ⟨f, f1, fun i m m' => b (e₀ + 1) _ (((isHomogeneous_X_pow m' e₀).mul (f1 i m)).sub
    ((isHomogeneous_X_pow m e₀).mul (f1 i m'))) fun l => ?_, fun j m => b d _ ((IsHomogeneous.sum _ _ _ fun i _ =>
      hom (hG j) (f1 i m) i).sub ((isHomogeneous_X_pow m e₀).mul (hη j))) fun l => ?_⟩
  · have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (X m ^ e₀) (f2 i m' l)) (Ideal.mul_mem_left _ (X m' ^ e₀) (f2 i m l))
    convert this using 1
    ring
  · have := Ideal.sub_mem _ ((hom_isSaturated (gen G)).mul_mem_left (X m ^ e₀) (hgSpec j l))
      (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (pderiv i (G j)) (f2 i m l))
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (pderiv _ (G j))]
    ring

theorem transfer_injective_holdsGenerically (satLaws2 : SaturationLaws) (gb : GeneratorLaws) (syzygyBasis : GenericSyzygyBasis) (simplex2 : weightedSimplex) [IsDomain A] [CharZero A] [Fintype J] {d : ℕ}
    {E : Type} [Field E] (ι : A →+* E) (inj : Function.Injective ι) (G : J → Poly2 N A) (ξ : Fin p → J → Poly2 N A)
    (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ i j, (ξ i j).IsHomogeneous d)
    (h : ∀ v : Fin p → E, IsLocalRepresentative (quarterMin ι G) (∑ i, v i • quarterMin ι (ξ i)) → v = 0) :
    HoldsGenerically A fun L _ φ => ∀ v : Fin p → L, IsLocalRepresentative (quarterMin φ G) (∑ i, v i • quarterMin φ (ξ i)) → v = 0 := by
  obtain ⟨e, u, u0, hu⟩ := simplex2 N A J G (fun _ => d) hG
  obtain ⟨q, z, hqzSpec, u', huSpec, hu'⟩ := syzygyBasis N A J _ _ G (fun _ => d) (transferSyzygyMatrix e G ξ) (Sum.elim (fun _ => 0) fun _ => e + 1) hG
  have z0 : ∀ t s, z t (.inl s) = 0 := fun t s => by
    have m : ∀ a, ∑ b, transferSyzygyMatrix e (quarterMin ι G) (fun s => quarterMin ι (ξ s)) a b * map ι (z t b) ∈ hom_isSaturated (gen (quarterMin ι G)) := fun a => by
      have := Ideal.mem_map_of_mem (map ι) ((hqzSpec t).2 a)
      rw [← ((gb N A J G).2.2.2 E ι).1, map_sum] at this
      simp only [map_mul, map_transferSyzygyMatrix] at this
      exact (satLaws2 N E _).1 this
    choose a ha using fun s => const ((hqzSpec t).1 (.inl s))
    have := h (fun s => ι (a s)) ⟨e, fun i l => map ι (z t (.inr (i, l))), fun i l => ((hqzSpec t).1 (.inr (i, l))).map ι,
      fun i l l' => ?_, fun j l => ?_⟩
    · rw [ha, (map_eq_zero_iff ι inj).1 (congrFun this s), map_zero]
    · have := m (.inl (i, l, l'))
      rwa [syzygy_matrix_inl_row_sum] at this
    · have := m (.inr (j, l))
      rwa [syzygy_matrix_inr_row_sum e _ _ (fun b => map ι (z t b)) (fun s => ι (a s)) fun s => by rw [ha, map_C]] at this
  refine ⟨u * u', mul_ne_zero u0 huSpec, fun L _ φ hφ v hWitness => ?_⟩
  rw [map_mul] at hφ
  obtain ⟨f, f1, f2, hfSpec⟩ := exists_homogeneous_derivation_lift satLaws2 (d := d) (fun j => (hG j).map φ) (fun j => by
    rw [Finset.sum_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ => by
      rw [Pi.smul_apply, smul_eq_C_mul]
      exact ((hξ i j).map φ).C_mul _) (hu L φ (left_ne_zero_of_mul hφ)) hWitness
  obtain ⟨c, hc⟩ := hu' L φ (right_ne_zero_of_mul hφ) (Sum.elim (fun s => C (v s)) fun b => f b.1 b.2) (by
    rintro (s | b)
    · exact isHomogeneous_C _ _
    · exact f1 _ _) (by
    simp only [map_transferSyzygyMatrix]
    rintro (⟨i, l, l'⟩ | ⟨j, l⟩)
    · rw [syzygy_matrix_inl_row_sum]
      exact f2 i l l'
    · rw [syzygy_matrix_inr_row_sum e _ _ _ v fun s => rfl]
      exact hfSpec j l)
  funext s
  have := hc (.inl s)
  simp only [z0, map_zero, mul_zero, Finset.sum_const_zero] at this
  exact C_eq_zero.1 this

end ProjectiveVarieties2.DerivationTransferSyzygies

namespace ProjectiveVarieties2

theorem transfer_rigidity_generic : SaturationLaws → GeneratorLaws → GenericSyzygyBasis → weightedSimplex → IndependenceSpreads := by
  intro satLaws2 gb syzygyBasis simplex2 N d p E J _ _ _ G₀ hGZero hd h
  obtain ⟨S, hS⟩ : ∃ S, S = Subring.closure {c | ∃ j α, c = (G₀ j).coeff α ∨ ∃ i, c = (hGZero i j).coeff α} := ⟨_, rfl⟩
  have up : ∀ f : Poly2 N E, (∀ α, f.coeff α ∈ S) → ∃ f' : Poly2 N S, map S.subtype f' = f := fun f hf =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hf α⟩, rfl⟩
  choose G₁ hG using fun j => up (G₀ j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inl rfl⟩)
  choose ξ₁ hξ using fun i j => up (hGZero i j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inr ⟨i, rfl⟩⟩)
  have e1 : quarterMin S.subtype G₁ = G₀ := funext hG
  have e2 : ∀ i, quarterMin S.subtype (ξ₁ i) = hGZero i := fun i => funext (hξ i)
  obtain ⟨u, u0, hu⟩ := DerivationTransferSyzygies.transfer_injective_holdsGenerically satLaws2 gb syzygyBasis simplex2 (d := d) S.subtype S.subtype_injective G₁ ξ₁
    (fun j => .of_map S.subtype_injective (hG j ▸ (hd j).1))
    (fun i j => .of_map S.subtype_injective (hξ i j ▸ (hd j).2 i)) (by simpa only [e1, e2] using h)
  refine ⟨{(u : E)⁻¹}, Set.finite_singleton _, fun A _ ι G ξ inj hT c1 c2 L _ φ v hWitness => ?_⟩
  have le : S ≤ ι.range := hS.le.trans (Subring.closure_le.2 (by
    rintro _ ⟨j, α, rfl | ⟨i, rfl⟩⟩
    · exact ⟨(G j).coeff α, by rw [← c1, quarterMin, coeff_map]⟩
    · exact ⟨(ξ i j).coeff α, by rw [← c2, quarterMin, coeff_map]⟩))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S →+* A, ι.comp ψ = S.subtype := by
    let e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b x => inj (congrArg Subtype.val x), ι.rangeRestrict_surjective⟩
    exact ⟨e.symm.toRingHom.comp (Subring.inclusion le),
      RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion le a))⟩
  have tr : ∀ (F : J → Poly2 N A) (F₁ : J → Poly2 N S), quarterMin ι F = quarterMin S.subtype F₁ → quarterMin (φ.comp ψ) F₁ = quarterMin φ F := fun F F₁ x =>
    funext fun j => by
      have : map ψ (F₁ j) = F j := map_injective ι inj (by rw [map_map, hψ]; exact (congrFun x j).symm)
      rw [quarterMin, quarterMin, ← map_map, this]
  obtain ⟨a, ha⟩ := hT rfl
  have un : ψ u * a = 1 := inj (by
    rw [map_mul, ha, map_one, show ι (ψ u) = u from RingHom.congr_fun hψ u]
    exact mul_inv_cancel₀ fun x => u0 (Subtype.ext x))
  refine hu L (φ.comp ψ) (left_ne_zero_of_mul_eq_one (b := φ a) ?_) v ?_
  · rw [RingHom.comp_apply, ← map_mul, un, map_one]
  · simpa only [tr G G₁ (c1.trans e1.symm), fun i => tr (ξ i) (ξ₁ i) ((c2 i).trans (e2 i).symm)] using hWitness

end ProjectiveVarieties2
