/- Reading edition
Couples a family of random variables with uniform residues modulo coprime products, bounds
congruence failure under renamings by total variation, and deduces disjoint stabilizer
sets preserving each congruence class.
-/

module

public import P.Auxiliary.C.CoprimeResidueCouplings

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Approximation13
open PrimeCoordinates (digitIndex coord2)
open Encoding2

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_local_crt_lift (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : SampleDomain → σ → ℤ, Loc F ∧
      (pairConsistencyIndicator.map F = Measure.pi fun α => uniformMod (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : SampleDomain,
        ω (digitIndex (Q b α) (idx (b, α))) = ω' (digitIndex (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : SampleDomain → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => coord2 (Q b α) (idx (b, α)) ω
  have hE : Uniform2 E := PrimeCoordinates.Locality.nondegenerate_comp_equiv
    (nondegenerate_coords_of_embedding (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    map_val_eq_uniform hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, coord2, hω]

theorem local_model_log_estimate {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : finiteRenamingGroup, ∀ b α, ∀ h : finiteRenamingGroup,
      (∀ ω, (g⁻¹ * h * g : finiteRenamingGroup).1 ω (digitIndex (Q b α) (idx (b, α))) =
        ω (digitIndex (Q b α) (idx (b, α)))) →
      pairConsistencyIndicator.real {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b α]} ≤
        2 * totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => uniformMod (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, hResidue, hres⟩ := exists_local_crt_lift hQ hc idx
  let residueMap : SampleDomain → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have hLoc17 : Loc residueMap := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := exists_renaming_coupling hF hLoc17
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | rename2 g F ω ≠ residueMap ω}
  have hA : pairConsistencyIndicator.real A ≤ totalVariationDistance (pairConsistencyIndicator.map residueMap) (Measure.pi fun α => uniformMod (∏ b, Q b α : ℕ)) := by
    rw [total_variation_symm, ← hResidue]; exact hg
  have hpre : pairConsistencyIndicator.real (h.1.symm ⁻¹' A) ≤ pairConsistencyIndicator.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (measurable_renaming h⁻¹).aemeasurable (μ := pairConsistencyIndicator) A
    rwa [map_renaming_eq_self] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [rename2, Function.comp_apply, residueMap] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem exists_stabilizers_of_uniform_residues {R : GrowthScale} {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.UniformResidues Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.CompatibleOrder (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => local_model_log_estimate (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset CoordSlot := fun b i =>
    Finset.univ.image fun α => digitIndex (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : finiteRenamingGroup).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.const_mul2 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Approximation13
