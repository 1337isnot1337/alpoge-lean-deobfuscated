/- Reading edition
Shows a submodule W lies inside Z when an infinite-dimensional algebra acts on both, W is
Z plus finitely many vectors, and nonzero elements act surjectively on W modulo Z.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.InfiniteActionComparison

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def mulLinearMap3 (W : Submodule K L) (A : Subalgebra K L) (hWStable2 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, hWStable2 f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem le_of_infinite_algebra_action (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (hBSubset2 : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (hWStable2 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (hZStable : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (hSurj33 : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set preB : Set W := {x | (x : L) ∈ B}
  have hBs : preB.Finite := hB.preimage (Subtype.val_injective.injOn)
  have hSpanTop : Submodule.span K (Z'.mkQ '' preB) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have hYMem : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have hImageEq : W.subtype '' preB = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, hBSubset2 hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K preB).map W.subtype := by
      rw [← Submodule.span_image, hImageEq]; exact hy
    obtain ⟨y', hyPrimeMem, hMkEq⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from hMkEq, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hyPrimeMem
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← hSpanTop]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (mulLinearMap3 W A hWStable2 f) (fun q hq => hZStable f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [mulLinearMap3, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [mulLinearMap3]
        rfl }
  have hKerNeBot : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, hfNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  intro q hq
  obtain ⟨q', hQMem, hq'⟩ := hSurj33 f f.2 (by simpa using hfNe) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', hQMem⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, mulLinearMap3] using this
  simpa using Z.sub_mem hfq hq'

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.InfiniteActionComparison
