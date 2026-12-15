/- Reading edition
Combines a complex differential field extension, iterated base change of maps and complex
integral tensor existence to establish existence of integral tensors over algebraically
closed fields.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationTransferLemmas

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2
open Set SmoothHypersurfaces2

theorem alg_closed_integral_tensor_exists : DirectionsIncluded → complexDifferentialFieldExtension → iteratedMapBaseChange → complexIntegralTensorExistence → algClosedIntegralTensorExistence := by
  intro _ hBaseAux scaleChain hAux k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := hBaseAux k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => DerivationTransferLemmas.map_mem_adjoin_range2 j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let restrictHom : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have hDerivMem : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => DerivationTransferLemmas.derivation_mem_adjoin3 (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let deltaLift : Fin p → Derivation ℂ A' A' := fun c => DerivationTransferLemmas.restrictDerivation4 A' (δ' c) (hDerivMem c)
  have _i := hr.rescaleUnit
  have hr' : IsDerivationStableModel (fun i => (restrictHom (τ i) : L)) δ' (fun i => (restrictHom (y i) : L)) A' :=
    ⟨rfl, DerivationTransferLemmas.rescaleUnit j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, hDerivMem⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp restrictHom, fun c =>
    (congrArg φ (Subtype.ext (hj c) : restrictHom (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, hScale⟩ := scaleChain k ℂ A A' J J' σ p u u' θ ϑ ν restrictHom δ deltaLift G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := hAux L p m A' (fun i => restrictHom (τ i)) δ' deltaLift (fun i => restrictHom (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (quarterMin restrictHom G) (quarterMin restrictHom G') (P.quarterMin restrictHom) (fun h => (M h).map restrictHom) (fun h => restrictHom ∘ a h) (fun h => restrictHom (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => hScale _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map restrictHom⟩
  have on : ∀ i, ((one2 (fun i => restrictHom (τ i)) i : A') : L) = j (one2 τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have hbNe : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((DerivationTransferLemmas.valuation_eq_one_iff10 O).2
      ⟨(map_ne_zero j).2 hbNe, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map restrictHom (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * multilinearContract π' (fun (t : Fin n) c => (((M h₀).map restrictHom (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, multilinearContract, DerivationTransferLemmas.sum_mul_prod_ite_eq] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := DerivationTransferLemmas.exists_linearIndependent_decomposition j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha hNe i I => ?_⟩
  obtain ⟨O', ho', cm, hComap⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (DerivationTransferLemmas.valuation_eq_one_iff10 O).1 hNe
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((DerivationTransferLemmas.valuation_eq_one_iff10 O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine hComap q c (fun l => (one2 τ i : A) * multilinearContract (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact DerivationTransferLemmas.mul_sum_prod_eq_sum_smul j c x (one2 τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end ProjectiveVarieties2
