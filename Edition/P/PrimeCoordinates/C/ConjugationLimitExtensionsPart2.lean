/- Reading edition
Constructs extensions realizing eventual limits of approximate group actions, transports
filtration pairs through twists, and builds directed colimits of dimension preserving maps
and extension sequences preserving Gram pairings.
-/

module

public import P.PrimeCoordinates.D.DimensionUltraproductLimits
public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperationsPart2
import P.PrimeCoordinates.D.DirectedSystemColimits
import P.PrimeCoordinates.E.EquivariantAsymptoticCompatibility

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → finitaryGL p := (exists_eventually_reindex_sequence ι).choose
structure ConjugationLimitExt (ι : ℕ ↪ ℕ) (S T : admissibleDefect K (finitaryGL p)) where
  E : Ext S T
  E' : Ext S (T.upper_companion (reindexHom p ι))
  srcConverges : ∀ x y t, (∀ᶠ n in atTop, pairing2 (S.src.a.toFiltration3 (approx p ι n) x) y = t) →
    pairing2 (E'.i.toFiltration3 x) (E.i.toFiltration3 y) = t
  tgtConverges : ∀ x y t, (∀ᶠ n in atTop, pairing2 (S.tgt.a.toFiltration3 (approx p ι n) x) y = t) →
    pairing2 (E'.i'.toFiltration3 x) (E.i'.toFiltration3 y) = t
private theorem pairing_lim_const_eq_of_eventually {M Ω : FiniteRankModel.{0} K} (U : DimensionUltraproduct (hyperfilter ℕ) (fun _ => M) Ω) (one : M.mass2 = 1)
    {x : ℕ → M.F} (hx : IsFlatAt (hyperfilter ℕ) (N := fun _ => M) x) (y : M.F) {t : ℝ}
    (h : ∀ᶠ n in atTop, pairing2 (x n) y = t) : pairing2 (U.lim x) (U.lim fun _ => y) = t :=
  tendsto_nhds_unique (U.tendsto_scaled_inner (fun _ => one) hx (IsFlatAt.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e => e.symm))
theorem exists_shift_weighted_dist_le (ι : ℕ ↪ ℕ) (S : admissibleDefect K (finitaryGL p)) : ∃ T, Nonempty (ConjugationLimitExt ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) S
  have hc (g : finitaryGL p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = reindexHom p ι g := Nat.hyperfilter_le_atTop
        ((exists_eventually_reindex_sequence ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := ChartMaximization.exists_flat_map_of_eventually_conjugate ⟨E.U, E.act⟩ (approx p ι) (reindexHom p ι) hc
  obtain ⟨j', hj'⟩ := ChartMaximization.exists_flat_map_of_eventually_conjugate ⟨E.U', E.act'⟩ (approx p ι) (reindexHom p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x => ?_⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · change T.d.toFiltration3 (j.toFiltration3 x) = j'.toFiltration3 (S.d.toFiltration3 x)
    rw [(hj x).2, E.dimension_map_lim (hj x).1, (hj' _).2]
    simp only [EquivariantDimensionMap.toFiltration_equivariant]
  · show pairing2 (j.toFiltration3 x) _ = t
    rw [(hj x).2, E.source_embedding_eq_lim_const]; exact pairing_lim_const_eq_of_eventually E.U S.src.one (hj x).1 y h
  · show pairing2 (j'.toFiltration3 x) _ = t
    rw [(hj' x).2, E.target_embedding_eq_lim_const]; exact pairing_lim_const_eq_of_eventually E.U' S.tgt.one (hj' x).1 y h
section LiftTransport
variable {ι : ℕ ↪ ℕ} {O P : AdmissibleData K (finitaryGL p)} (i : EquivariantEmbedding O.a P.a)
  (j : EquivariantEmbedding O.a (P.a.comp (reindexHom p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, pairing2 (O.a.toFiltration3 (approx p ι n) x) y = t) → pairing2 (j.toFiltration3 x) (i.toFiltration3 y) = t)
include h
private theorem map_eq_of_eventually {x y} (e : ∀ᶠ n in atTop, O.a.toFiltration3 (approx p ι n) x = y) :
    j.toFiltration3 x = i.toFiltration3 y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy : pairing2 (j.toFiltration3 x) (i.toFiltration3 y) = pairing2 y y := h x y _ (e.mono fun m hm => by rw [hm])
  have hx : pairing2 (j.toFiltration3 x) (j.toFiltration3 x) = pairing2 y y :=
    (gram_mapFiltration _ _ x x).trans (hn ▸ (gram_mapFiltration _ _ x x).symm)
  have hy : pairing2 (i.toFiltration3 y) (i.toFiltration3 y) = pairing2 y y := gram_mapFiltration _ _ y y
  simp only [pairing2, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem transport_eqv_twist (X : EquivariantFiltrationPair O.a) : (X.transfer3 j).Eqv ((X.transfer3 i).upper_companion ι) := by
  refine ⟨map_eq_of_eventually i j h ?_, map_eq_of_eventually i j h ?_⟩ <;> unfold approx
  · filter_upwards [(exists_eventually_reindex_sequence ι).choose_spec.1 (e p 0)] with n hn
    rw [X.F_equivariant2 _ _ (e_ne_zero2 0), hn]
  · filter_upwards [(exists_eventually_reindex_sequence ι).choose_spec.2.1 _ (admissible_coordForm (p := p) 0)] with n hn
    rw [X.H_equivariant _ _ (admissible_coordForm 0)]
    exact congrArg X.H hn
end LiftTransport
private theorem gram_action_inv {M : FiniteRankModel.{0} K} (a : GroupAction2 G M) (g : G) (x y : M.F) :
    pairing2 (a.toFiltration3 g x) y = pairing2 x (a.toFiltration3 g⁻¹ y) := by
  conv_lhs => rw [← a.act_one y, ← mul_inv_cancel g, a.act_mul]
  exact gram_mapFiltration _ _ x _
namespace ConjugationLimitExt
variable {ι : ℕ ↪ ℕ} {S T : admissibleDefect K (finitaryGL p)} (σ : ConjugationLimitExt ι S T)
theorem torsion_eq_iff_mod_eq (X : EquivariantFiltrationPair S.src.a) : (X.transfer3 σ.E'.i).Eqv ((X.transfer3 σ.E.i).upper_companion ι) :=
  transport_eqv_twist σ.E.i σ.E'.i σ.srcConverges X
theorem tgt_transport_eqv (X : EquivariantFiltrationPair S.tgt.a) : (X.transfer3 σ.E'.i').Eqv ((X.transfer3 σ.E.i').upper_companion ι) :=
  transport_eqv_twist σ.E.i' σ.E'.i' σ.tgtConverges X
theorem cellSplit_transport (X : EquivariantFiltrationPair S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, coordForm2 p n v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (X.F v) (X.H ψ) A) (v ψ)
    (hWitness : coordForm2 p (ι n) v = 0) (hψ : IsAdmissibleForm p ψ) (h' : ψ v ≠ 0) :
    Filtration2.IsCellSplit ((X.transfer3 σ.E.i).F v) ((X.transfer3 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, pairing2 (S.src.a.toFiltration3 (approx p ι m) (Filtration2.indicator2 A)) (X.F v) = 0 ∧
      pairing2 (S.src.a.toFiltration3 (approx p ι m) (Filtration2.indicator2 A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(exists_eventually_reindex_sequence ι).choose_spec.2.1 _ (admissible_coordForm (p := p) n)] with m hm
    generalize (exists_eventually_reindex_sequence (p := p) ι).choose m = g at hm ⊢
    have hVNeZero : v ≠ 0 := fun e => h' (by rw [e, map_zero])
    have hw : coordForm2 p n ((g⁻¹ : finitaryGL p).1 v) = 0 := by
      change dualAction g (coordForm2 p n) v = 0
      rw [hm, embedForm_coordForm, hWitness]
    have hw' : dualAction g⁻¹ ψ ((g⁻¹ : finitaryGL p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : finitaryGL p).1.symm ((g⁻¹ : finitaryGL p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [gram_action_inv, gram_action_inv, X.F_equivariant2 _ _ hVNeZero, X.H_equivariant _ _ hψ]
    exact X.gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm n)) h hw (hψ.dualAction _) hw'
  have hA : Filtration2.indicator2 (σ.E'.i.hom.app Unit A) = σ.E'.i.toFiltration3 (Filtration2.indicator2 A) := (mapFiltration_indicator _ _ A).symm
  change pairing2 _ (σ.E.i.toFiltration3 _) + pairing2 _ (σ.E.i.toFiltration3 _) = 0
  rw [hA, σ.srcConverges _ _ _ (zero.mono fun _ e => e.1),
    σ.srcConverges _ _ _ (zero.mono fun _ e => e.2), add_zero]
end ConjugationLimitExt
def EquivariantEmbedding.twistTransfer {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
    (i : EquivariantEmbedding (a.comp (tau2 p)) b) : EquivariantEmbedding a (b.comp (tau2 p)) where
  hom := i.hom
  size2 := i.size2
  hEquivariant g ι _ S := by
    have h := i.hEquivariant (tau2 p g) ι S
    simp only [GroupAction2.comp, tau_tau] at h
    exact h
def Ext.twistTransfer {S T : admissibleDefect K (finitaryGL p)} (E : Ext (S.upper_companion (tau2 p)) T) : Ext S (T.upper_companion (tau2 p)) :=
  ⟨E.i.twistTransfer, E.i'.twistTransfer, E.comm⟩
theorem exists_fixed_asymptotic_ext (O : AdmissibleData K G) (V : O.M.F) (hV : ∀ g, O.a.toFiltration3 g V = V) :
    ∃ (O' : AdmissibleData K G) (c : EquivariantDimensionMap O.a O'.a) (V' : O'.M.F),
      FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap V V' ∧ ∀ g, O'.a.toFiltration3 g V' = V' :=
  Truncation2.exists_fixed_asymptotic_ext O V hV
theorem opposite_cancels_map {M N : FiniteRankModel.{0} K} {c : FiniteRankModel.DimensionPreservingMap M N} {V V'} (h : FiniteRankModel.AsymptoticCompatibility c V V')
    {x x' : M.F} (ho : Filtration2.IsOpposite x x') (hk : Filtration2.CancelsOnSteps x x' V) : Filtration2.IsOpposite (c.toFiltration3 x) (c.toFiltration3 x') ∧
      Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') (c.toFiltration3 V) ∧ Filtration2.CancelsOnSteps (c.toFiltration3 x) (c.toFiltration3 x') V' :=
  Truncation2.opposite_cancels_map h ho hk
theorem exists_ext_compat_pair (S : admissibleDefect K G) (b b' : S.src.M.F) (h : Filtration2.IsOpposite (S.d.toFiltration3 b) (S.d.toFiltration3 b'))
    (hb : ∀ g, S.src.a.toFiltration3 g b = b) (hb' : ∀ g, S.src.a.toFiltration3 g b' = b') :
    ∃ (T : admissibleDefect K G) (E : Ext S T) (c : EquivariantDimensionMap S.src.a T.src.a),
      FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap b (E.i.toFiltration3 b') ∧ (∀ x, Filtration2.CancelsOnSteps b b' x → c.toFiltration3 x = E.i.toFiltration3 x) ∧
      ∀ x, pairing2 (S.d.toFiltration3 x) (S.d.toFiltration3 b) ≤ pairing2 x b → Filtration2.CancelsOnSteps (S.d.toFiltration3 b) (S.d.toFiltration3 b') (S.d.toFiltration3 x) →
        T.d.toFiltration3 (c.toFiltration3 x) = E.i'.toFiltration3 (S.d.toFiltration3 x) :=
  Truncation2.exists_ext_compat_pair S b b' h hb hb'
theorem exists_maximizing_filtration (O : ℕ → AdmissibleData K G) (d : ∀ n, EquivariantDimensionMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : AdmissibleData K G) (l : ∀ n, EquivariantDimensionMap (O n).a Ω.a),
      (∀ n x, (l (n + 1)).toFiltration3 ((d n).toFiltration3 x) = (l n).toFiltration3 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).toFiltration3 (x m) ∧ y (m + 1) = (d m).toFiltration3 (y m) ∧ pairing2 (x m) (y m) = t) →
        pairing2 ((l n).toFiltration3 (x n)) ((l n).toFiltration3 (y n)) = t :=
  ChartMaximization.exists_maximizing_filtration O d
theorem exists_colimit_ext (S : ℕ → admissibleDefect K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : admissibleDefect K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  ChartMaximization.exists_colimit_ext S E

end AuxiliaryTheory.PrimeCoordinates
