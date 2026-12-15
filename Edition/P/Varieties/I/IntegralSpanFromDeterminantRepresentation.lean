/- Reading edition
Shows that the form laws together with a determinant representation of projective
varieties yield the integral span characterization, by extracting generators and clearing
denominators along a primitive form.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.N.NonvanishingMinorsAndIntegralBases

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2

theorem integral_span_of_determinant_rep : FormLaws → DeterminantRepresentation → IntegralSpanCharacterization := by
  intro k hBase s N n d a b L _ _ O F hGeom hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := hBase s N n d a b L _ hGeom
  obtain ⟨⟨e, -, he⟩, hRepBound⟩ := k.components3 s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : IsMultihomogeneous d F := by
    have h := hGeom.isMultihomogeneous_action
    unfold IsMultihomogeneous at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have hMapComm : ∀ β, map O.subtype (components3 d F β) = components3 d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (hRepBound O F hmul).1 β⟩
      rw [hMapComm]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have hGHomog : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, hDetProp, -⟩ := k.determinantForm s N d L G hGHomog
    have hGNeZero : determinantForm G ≠ 0 := hFG ▸ hGeom.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := hDetProp (Matrix.updateRow 1 j u)
      have h2 := hDetProp (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, Homogenization2.det_updateRow_one, Homogenization2.det_updateRow_one] at h1
      exact (C_injective _ _ (mul_right_cancel₀ hGNeZero h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (Homogenization2.finite_range_coeff2 (determinantForm G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, hBounds, hG0Eq⟩ := Homogenization2.exists_integral_basis3 O G hli hfin
    have hd' : ∀ l, (quarterMin O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (hBounds l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, hG0Homog, -, -, hG0Content, -⟩ := k.determinantForm s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, hLSpec, -⟩ := k.determinantForm s N d L _ hd'
    obtain ⟨γ₀, hGammaZero⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * determinantForm G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, hG0Content, ← coeff_map O.subtype F γ₀, hFG, hGammaZero, ← hLSpec]
      congr 1
      funext j
      exact hG0Eq _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, hVInv⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have hSpanMem : ∀ x ∈ Submodule.span O (Set.range (components3 d (determinantForm G₀))),
        u • x ∈ Submodule.span O (Set.range (components3 d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (components3 d F)) := fun l => by
      have h := hSpanMem _ (hG0Homog γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, hVInv, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (hG0Eq _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end ProjectiveVarieties2
