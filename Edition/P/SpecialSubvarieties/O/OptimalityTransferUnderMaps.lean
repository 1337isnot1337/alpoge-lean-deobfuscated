/- Reading edition
Proves least special closures and optimal subsets pull back along maps, and defines a
transfer compatibility condition established for group actions with orbit relations.
-/

import P.MixedShimura.P.ProjectiveClosedSetTransfer
import P.MixedShimura.C.ClosedSetLatticeEmbeddings
import P.AdditionalResults.G.GroupSaturationOfClosedSystems

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial MixedShimura2 MixedShimura2.ProjectiveTransfer
variable {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {θ : A' → κ → ℂ} {σ : A → A'}

section
variable {𝓕 : Set (A → ℂ)} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'} (h : K.ClosedLatticeEmbedding.ClosedSetUnionIsomorphism X 𝓕 X' 𝓕' φ) {isSpecial : Set A' → Prop}
include h
theorem is_least_special_of_pullback {W S : Set A} (hClosedW : F.Closed2 X 𝓕 W) (cS : F.Closed2 X 𝓕 S)
    (l : IsLeast {S' | isSpecial S' ∧ φ W ⊆ S'} (φ S)) : IsLeast {S | (F.Closed2 X 𝓕 S ∧ isSpecial (φ S)) ∧ W ⊆ S} S :=
  ⟨⟨⟨cS, l.1.1⟩, K.ClosedLatticeEmbedding.subset_of_image_subset h hClosedW cS l.1.2⟩, fun _ x => K.ClosedLatticeEmbedding.subset_of_image_subset h cS x.1.1 (l.2 ⟨x.1.2, K.ClosedLatticeEmbedding.mono h x.2⟩)⟩
theorem optimal_pullback_of_closure (no : F.NoetherianClosedSystem X' 𝓕') (outSlot : F.hasSpecialClosure X' 𝓕' isSpecial) (hSource3 : F.NoetherianClosedSystem X 𝓕)
    (hTarget2 : F.hasSpecialClosure X 𝓕 fun S => F.Closed2 X 𝓕 S ∧ isSpecial (φ S)) (sY : isSpecial (φ X)) {V W : Set A} (hVClosed : F.Closed2 X 𝓕 V)
    (o : F.Optimal2 X 𝓕 (fun S => F.Closed2 X 𝓕 S ∧ isSpecial (φ S)) V W) : F.Optimal2 X' 𝓕' isSpecial (φ V) (φ W) := by
  have hSectionMassDefectEq : ∀ W, F.Subvariety2 X 𝓕 W →
      F.sectionMassDefect X' 𝓕' isSpecial (φ W) = F.sectionMassDefect X 𝓕 (fun S => F.Closed2 X 𝓕 S ∧ isSpecial (φ S)) W := fun W s => by
    obtain ⟨S', l⟩ := outSlot.2 _ ((K.ClosedLatticeEmbedding.subvariety_iff_map h s.1).1 s)
    obtain ⟨S, c, rfl⟩ := K.ClosedLatticeEmbedding.exists_closed_preimage h (outSlot.1 _ l.1.1).1 (l.2 ⟨sY, (K.ClosedLatticeEmbedding.commutant_bound_of_pow_sub h s.1).2⟩)
    unfold F.sectionMassDefect
    rw [K.ClosedLatticeEmbedding.sInf_dim_eq_least no.bdd outSlot.1 l, K.ClosedLatticeEmbedding.sInf_dim_eq_least hSource3.bdd hTarget2.1 (is_least_special_of_pullback h s.1 c l), K.ClosedLatticeEmbedding.dim_eq3 h c,
      K.ClosedLatticeEmbedding.dim_eq3 h s.1]
  refine ⟨(K.ClosedLatticeEmbedding.subvariety_iff_map h o.1.1).1 o.1, K.ClosedLatticeEmbedding.mono h o.2.1, fun W' x y z => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := K.ClosedLatticeEmbedding.exists_closed_preimage h x.1 (z.trans (K.ClosedLatticeEmbedding.commutant_bound_of_pow_sub h hVClosed).2)
  have s := (K.ClosedLatticeEmbedding.subvariety_iff_map h c).2 x
  rw [hSectionMassDefectEq W o.1, hSectionMassDefectEq W₁ s]
  exact o.2.2 W₁ s ((K.ClosedLatticeEmbedding.ssubset_iff_map_ssubset h o.1.1 c).2 y) (K.ClosedLatticeEmbedding.subset_of_image_subset h c hVClosed z)
end

def transferCompatible (X : Set A) (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A') (isSpecial : Set A' → Prop) (family5 : Set (A → ℂ))
    (hSpecial : Set A → Prop) (R : A → A → Prop) (𝒟 : Set (Set A)) : Prop := ∀ V, F.Closed2 X family5 V →
  F.Closed2 X (F.coordForm fun p => θ (σ p)) V ∧ ∀ W₀, F.Optimal2 X family5 hSpecial V W₀ →
    (∃ W', F.Optimal2 X' (F.coordForm θ) isSpecial (up X' θ σ V) W' ∧ W₀ = hull2 R {p ∈ X | σ p ∈ W'} ∧ ∀ D ∈ 𝒟,
      IsLeast {S | isSpecial S ∧ W' ⊆ S} (up X' θ σ D) → IsLeast {S | hSpecial S ∧ W₀ ⊆ S} (hull2 R D)) ∧
    ∀ p ∈ W₀, ∃ W', F.Optimal2 X' (F.coordForm θ) isSpecial (up X' θ σ V) W' ∧ σ p ∈ W' ∧ F.dim X' (F.coordForm θ) W' = F.dim X family5 W₀

theorem transfer_compatible_of_group_action (n1 : F.hNPos4) (hLower8 : F.ProductExpansionNormBounds) (tr : ProjectedTransportBound) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {isSpecial : Set A' → Prop} {family5 : Set (A → ℂ)} {hSpecial : Set A → Prop} {R : A → A → Prop}
    (no : F.NoetherianClosedSystem X' (F.coordForm θ)) (outSlot : F.hasSpecialClosure X' (F.coordForm θ) isSpecial)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : isSpecial (up X' θ σ X))
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.Closed2 X' (F.coordForm θ) W → F.Closed2 X (F.coordForm fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (hFiniteReps : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, NonzeroScalarProportional (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, NonzeroScalarProportional (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ family5, F.Closed2 X (F.coordForm fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.coordForm θ, ∃ f ∈ family5, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, hSpecial S ↔ ∃ D ∈ 𝒟, S = hull2 R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, isSpecial S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    transferCompatible X X' θ σ isSpecial family5 hSpecial R 𝒟 := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, NonzeroScalarProportional (θ (σ p)) (θ (σ q)) → NonzeroScalarProportional (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((mem_closed_of_proportional (mv γ hγ _ (inter_linear_conditions ne u)) hp hq e).2 ⟨hp, u, proportional_refl _⟩).2.2
  have hYClosed := (outSlot.1 _ sY).1
  have hSelfClosed : ∀ 𝓕 : Set (A → ℂ), F.Closed2 X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have hPreimageUpEq : ∀ W, F.Closed2 X (F.coordForm fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (mem_up_iff m c h.1).1 h.2, fun h => ⟨closed_subset_ambient c h, (mem_up_iff m c (closed_subset_ambient c h)).2 h⟩⟩
  have hUpSubset : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  have hy : K.ClosedLatticeEmbedding.ClosedSetUnionIsomorphism X (F.coordForm fun p => θ (σ p)) X' (F.coordForm θ) (up X' θ σ) := K.ClosedLatticeEmbedding.ClosedSetUnionIsomorphism.mk
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨closed_up_of_closed_image hYClosed c, hUpSubset W (closed_subset_ambient c)⟩, fun W c W₁ c₁ e => by rw [← hPreimageUpEq W c, e, hPreimageUpEq W₁ c₁],
      fun W' c => ⟨_, dropUnit m c.1, up_preimage_eq_of_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := dropUnit m (no.union _ _ (closed_up_of_closed_image hYClosed c) (closed_up_of_closed_image hYClosed c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [hPreimageUpEq W c, hPreimageUpEq W₁ c₁] at this)
    (by simpa using dropUnit m no.empty) (hSelfClosed _)
  obtain ⟨hSource3, hTarget2, -, -⟩ := tr A A' X (F.coordForm fun p => θ (σ p))
    (fun S => F.Closed2 X (F.coordForm fun p => θ (σ p)) S ∧ isSpecial (up X' θ σ S)) X' _ isSpecial (up X' θ σ) no outSlot ⟨hSelfClosed _, sY⟩
    hy.U hy.e hy.B hy.Uc hy.c0 fun _ => Iff.rfl
  have hActionInverse : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, hull2 R W = F.hom_isSaturated a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have hSubsetSaturation : ∀ W ⊆ X, W ⊆ F.hom_isSaturated a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, hGZeroSpec, hFiniteReps⟩ := hFiniteReps
  have hClosedOrbitFinite : ∀ W, F.Closed2 X (F.coordForm fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.Closed2 X (F.coordForm fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(hGZeroSpec.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := hFiniteReps γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (closed_subset_ambient c hp)
        have v := (hActionInverse _ he p (closed_subset_ambient c hp)).2
        exact ⟨_, (mem_closed_of_proportional c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (mem_closed_of_proportional c (closed_subset_ambient c hp) (am _ he _ (closed_subset_ambient c hp)) (z _ (closed_subset_ambient c hp))).2 hp, k p (closed_subset_ambient c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (closed_up_of_closed_image hYClosed c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (closed_subset_ambient c hq), by rw [(hActionInverse γ hγ q (closed_subset_ambient c hq)).1]; exact (mem_up_iff m c (closed_subset_ambient c hq)).2 hq⟩
      · exact fun h => ⟨_, (mem_up_iff m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (hActionInverse γ hγ p h.1).2⟩
  have hClosedIffSaturated : ∀ W, F.Closed2 X family5 W ↔ F.Closed2 X (F.coordForm fun p => θ (σ p)) W ∧ F.hom_isSaturated a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨closed_of_separating_functions (closed_subset_ambient c) fun p hp n => ?_, Set.Subset.antisymm ?_ (hSubsetSaturation W (closed_subset_ambient c))⟩
      · obtain ⟨f, hf, z, nz⟩ := exists_separator_of_closed c hp n
        obtain ⟨h, x, y, w⟩ := exists_separator_of_closed (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨closed_subset_ambient c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine closed_of_separating_functions (closed_subset_ambient c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((hLower8 A κ X _).1 W c).2.2
        (((hGZeroSpec.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (hActionInverse γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.coordForm θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (closed_subset_ambient c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (closed_subset_ambient c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := hFiniteReps _ (Γ.inv_mem hγ)
      have := (eq_zero_iff_of_proportional mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have hSaturationPreimageUp : ∀ D ⊆ X, F.hom_isSaturated a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.hom_isSaturated a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, proportional_refl _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  intro V hVClosed
  refine ⟨((hClosedIffSaturated V).1 hVClosed).1, fun W₀ o => ?_⟩
  obtain ⟨⟨W, hWidthBound, hChartCondition, hChartSpec⟩, hScaleLe⟩ := GrowthBounds.FixedField.exists_optimal_lift_of_saturated
    (SpecialSet2 := fun S => F.Closed2 X (F.coordForm fun p => θ (σ p)) S ∧ isSpecial (up X' θ σ S)) (isSpecial := hSpecial) hClosedIffSaturated n1 hSource3 ac hClosedOrbitFinite
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (hUpSubset S (closed_subset_ambient c))).1 s
      have c' := (hClosedOrbitFinite S c).2 γ hγ
      refine ⟨c', (s1 _ (hUpSubset _ (closed_subset_ambient c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((mem_up_iff m c (closed_subset_ambient c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (closed_subset_ambient c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (mem_up_iff m c u).1 (e.symm.subset ⟨m p u, p, hp, proportional_refl _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (hUpSubset D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨dropUnit m (outSlot.1 _ s).1, by rwa [up_preimage_eq_of_subset m (outSlot.1 _ s).1 (hUpSubset D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, hSaturationPreimageUp D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (hUpSubset S (closed_subset_ambient c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← hSaturationPreimageUp D (dX D hD).1, ← e', hPreimageUpEq S c]⟩⟩) hTarget2 hVClosed o
  have tr := fun W => optimal_pullback_of_closure hy no outSlot hSource3 hTarget2 sY ((hClosedIffSaturated V).1 hVClosed).1 (W := W)
  refine ⟨⟨_, tr W hWidthBound, by rw [hPreimageUpEq W hWidthBound.1.1, hs W (closed_subset_ambient hWidthBound.1.1), hChartCondition], fun D hD h => ?_⟩, fun p hp => ?_⟩
  · have c := (outSlot.1 _ h.1.1).1
    have e := up_preimage_eq_of_subset m c (hUpSubset D (dX D hD).1)
    rw [hs D (dX D hD).1, ← hSaturationPreimageUp D (dX D hD).1]
    exact hChartSpec _ (is_least_special_of_pullback hy hWidthBound.1.1 (dropUnit m c) (by rwa [e]))
  · obtain ⟨W, x, y, z⟩ := hScaleLe p hp
    exact ⟨_, tr W x, (mem_up_iff m x.1.1 (closed_subset_ambient x.1.1 y)).2 y, (K.ClosedLatticeEmbedding.dim_eq3 hy x.1.1).symm.trans z⟩
end ZilberPink3.ProjectiveTransfer
