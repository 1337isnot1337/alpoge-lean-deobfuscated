/- Reading edition
Proves that a vector lying in every local span over valuation rings containing the
constants can be scaled into those spans uniformly, using linearly independent subfamilies
and adjoin denominators.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace uniform_scaling_into_local_span

open Submodule

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem smul_mem_span {V : ValuationSubring K} {S : Set W} {a : K} (ha : a ∈ V) {u : W}
    (hu : u ∈ span V S) : a • u ∈ span V S :=
  Submodule.smul_mem _ (⟨a, ha⟩ : V) hu

theorem mem_span_field_of_mem_span_valuation {V : ValuationSubring K} {S : Set W} {u : W} (hu : u ∈ span V S) :
    u ∈ span K S :=
  Submodule.span_le_restrictScalars V K S hu

theorem sum_smul_mem_span {V : ValuationSubring K} {e : Finset W} {f : W → K}
    (hf : ∀ j ∈ e, f j ∈ V) : ∑ j ∈ e, f j • j ∈ span V (e : Set W) :=
  Submodule.sum_mem _ fun j hj => smul_mem_span (hf j hj) (subset_span hj)

theorem coeff_mem_of_mem_span {V : ValuationSubring K} {e : Finset W} (he : LinearIndepOn K id (e : Set W))
    (x : W → K) {u : W} (hx : u = ∑ j ∈ e, x j • j) (hu : u ∈ span V (e : Set W)) :
    ∀ j ∈ e, x j ∈ V := by
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hu
  have hf' : ∑ j ∈ e, (f j : K) • j = u := hf
  intro j hj
  have h0 := linearIndepOn_finset_iff.mp he (fun j => x j - (f j : K)) (by
    simp only [id, sub_smul, Finset.sum_sub_distrib]
    rw [← hx, hf', sub_self]) j hj
  have : x j = f j := sub_eq_zero.mp h0
  rw [this]
  exact (f j).2

theorem exists_independent_subset_spanning (V : ValuationSubring K) (G : Finset W) :
    ∃ e ⊆ G, LinearIndepOn K id (e : Set W) ∧ ∀ g ∈ G, g ∈ span V (e : Set W) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert g G hg ih =>
    obtain ⟨e, heG, he, hSpan49⟩ := ih
    by_cases h1 : g ∈ span V (e : Set W)
    · refine ⟨e, heG.trans (Finset.subset_insert _ _), he, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      exacts [h1, hSpan49 x hx]
    by_cases h2 : g ∈ span K (e : Set W)
    · obtain ⟨l, -, hl⟩ := Submodule.mem_span_finset.mp h2
      have hExistsOut : ∃ j ∈ e, l j ∉ V := by
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        exact h1 (hl ▸ sum_smul_mem_span hc)
      obtain ⟨jZero, hj1, hCoeffNe5⟩ := hExistsOut
      obtain ⟨jMax, hj0, hmax⟩ := e.exists_max_image (fun j => V.valuation (l j)) ⟨jZero, hj1⟩
      have hJMaxNotMem : l jMax ∉ V := by
        intro h
        apply hCoeffNe5
        rw [← V.valuation_le_one_iff] at h ⊢
        exact (hmax jZero hj1).trans h
      have hJMaxNe : l jMax ≠ 0 := fun h => hJMaxNotMem (h ▸ V.zero_mem)
      have hinv : (l jMax)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hJMaxNotMem
      have hValNe : V.valuation (l jMax) ≠ 0 := by simpa using hJMaxNe
      have hMemSpan : jMax ∈ span V ((insert g (e.erase jMax) : Finset W) : Set W) := by
        have hsplit : g = l jMax • jMax + ∑ j ∈ e.erase jMax, l j • j := by
          rw [← hl]
          exact (Finset.add_sum_erase e (fun j => l j • j) hj0).symm
        have hPivotEq : jMax = (l jMax)⁻¹ • g - ∑ j ∈ e.erase jMax, ((l jMax)⁻¹ * l j) • j := by
          rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ hJMaxNe, one_smul, Finset.smul_sum]
          simp [smul_smul]
        have hmem : (l jMax)⁻¹ • g - ∑ j ∈ e.erase jMax, ((l jMax)⁻¹ * l j) • j ∈
            span V ((insert g (e.erase jMax) : Finset W) : Set W) := by
          refine Submodule.sub_mem _ (smul_mem_span hinv (subset_span (by simp)))
            (Submodule.sum_mem _ fun j hj => smul_mem_span ?_ (subset_span ?_))
          · rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
            exact (inv_mul_le_one₀ (zero_lt_iff.mpr hValNe)).mpr
              (hmax j (Finset.mem_of_mem_erase hj))
          · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)
        rwa [← hPivotEq] at hmem
      have hSpanExchange : ∀ j ∈ e, j ∈ span V ((insert g (e.erase jMax) : Finset W) : Set W) := by
        intro j hj
        by_cases hj' : j = jMax
        · rw [hj']
          exact hMemSpan
        · exact subset_span (by simp [hj', hj])
      refine ⟨insert g (e.erase jMax),
        Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans heG), ?_, ?_⟩
      · have hind : LinearIndepOn K id ((e.erase jMax : Finset W) : Set W) :=
          he.mono (by simp [Finset.coe_erase])
        rw [Finset.coe_insert]
        refine hind.insert ?_
        simp only [id, Set.image_id']
        intro hgMemSpan
        apply he.notMem_span hj0
        have hsub : ((insert g (e.erase jMax) : Finset W) : Set W) ⊆
            span K ((e.erase jMax : Finset W) : Set W) := by
          rw [Finset.coe_insert]
          exact Set.insert_subset hgMemSpan subset_span
        have := Submodule.span_le.mpr hsub (mem_span_field_of_mem_span_valuation hMemSpan)
        simpa [Finset.coe_erase] using this
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact subset_span (by simp)
        · exact Submodule.span_le.mpr hSpanExchange (hSpan49 x hx)
    · refine ⟨insert g e, Finset.insert_subset_insert _ heG, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact he.insert (by simpa using h2)
      · intro x hx
        have hmono : span V (e : Set W) ≤ span V ((insert g e : Finset W) : Set W) :=
          Submodule.span_mono (by simp [Set.subset_insert])
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact subset_span (by simp)
        · exact hmono (hSpan49 x hx)

variable {Ω : Type} [Field Ω] [Algebra Ω K]

variable (Ω) in
theorem exists_denominator_bound_adjoin (Y : Set K) (r : K) (hr : r ∈ Algebra.adjoin Ω Y) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring K, Y ⊆ V → ∀ c ∈ V,
      (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c * r ∈ V := by
  classical
  have h : r ∈ Subalgebra.toSubmodule (Algebra.adjoin Ω Y) := hr
  rw [Algebra.adjoin_eq_span] at h
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h
  refine ⟨Finset.univ.image f, fun V hY c hc hA => ?_⟩
  have hClosureLe4 : Submonoid.closure Y ≤ V.toSubring.toSubmonoid := Submonoid.closure_le.mpr hY
  rw [← hfg, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc]
  exact mul_mem (hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (hClosureLe4 (g i).2)

theorem mul_root_mem_of_monic (V : ValuationSubring K) (R : Subring K) (p : Polynomial R) (hp : p.Monic)
    (x c : K) (hpx : Polynomial.aeval x p = 0) (hc : c ∈ V)
    (hCoeffMem58 : ∀ i, c * (p.coeff i : K) ∈ V) : c * x ∈ V := by
  classical
  set q := p.map (algebraMap R K) with hqDef2
  have hq : q.Monic := hp.map _
  have hEvalZero : Polynomial.eval₂ (RingHom.id K) x q = 0 := by
    rw [hqDef2, Polynomial.eval₂_map]
    simpa [Polynomial.aeval_def] using hpx
  have h0 := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := c) hEvalZero
  set Q := q.scaleRoots c with hQDef
  have hQ : Q.Monic := (Polynomial.monic_scaleRoots_iff c).mpr hq
  have hCoeffsSub : (Q.coeffs : Set K) ⊆ V.toSubring := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hz
    show Q.coeff i ∈ V
    rw [hQDef, Polynomial.coeff_scaleRoots]
    by_cases hi : i < q.natDegree
    · obtain ⟨k, hk⟩ : ∃ k, q.natDegree - i = k + 1 := ⟨q.natDegree - i - 1, by omega⟩
      rw [hk, pow_succ, hqDef2, Polynomial.coeff_map]
      have := mul_mem (hCoeffMem58 i) (pow_mem hc k)
      convert this using 1
      show ((p.coeff i : R) : K) * (c ^ k * c) = c * (p.coeff i : K) * c ^ k
      ring
    · rw [Nat.sub_eq_zero_of_le (not_lt.mp hi), pow_zero, mul_one]
      rcases (not_lt.mp hi).eq_or_lt with h | h
      · rw [← h, hq.coeff_natDegree]
        exact V.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
        exact V.zero_mem
  have hint : IsIntegral V.toSubring (c * x) := by
    refine ⟨Q.toSubring _ hCoeffsSub, (Polynomial.monic_toSubring _ _ _).mpr hQ, ?_⟩
    rw [← Polynomial.map_toSubring Q V.toSubring hCoeffsSub, Polynomial.eval₂_map] at h0
    exact h0
  have hClosureLe4 : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  exact Subring.isIntegrallyClosedIn_iff.mp hClosureLe4 hint

variable (Ω) in
theorem exists_finset_smul_mem_shift (G e : Finset W) (w : W) (heG : e ⊆ G) (he : LinearIndepOn K id (e : Set W))
    (hSpan49 : ∀ g ∈ G, g ∈ span K (e : Set W))
    (hw : ∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ unitSubmodule G V) :
    ∃ A : Finset Ω, ∀ (V : ValuationSubring K) (c : K), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → (∀ g ∈ G, g ∈ span V (e : Set W)) →
        c • w ∈ unitSubmodule G V := by
  classical
  have hy : ∀ g, ∃ y : W → K, g ∈ G → ∑ j ∈ e, y j • j = g := fun g => by
    by_cases hg : g ∈ G
    · obtain ⟨y, -, hy⟩ := Submodule.mem_span_finset.mp (hSpan49 g hg)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose y hy using hy
  have hwK : w ∈ span K (e : Set W) := by
    have h1 : w ∈ span K (G : Set W) := mem_span_field_of_mem_span_valuation (hw ⊤ fun _ => trivial)
    exact Submodule.span_le.mpr (fun g hg => hSpan49 g hg) h1
  obtain ⟨x, -, hx⟩ := Submodule.mem_span_finset.mp hwK
  set Y : Finset K := G.biUnion fun g => e.image (y g) with hYDef
  set s : Set K := Set.range (algebraMap Ω K) ∪ (Y : Set K) with hsDef
  have hYSub : ∀ V : ValuationSubring K, (∀ g ∈ G, g ∈ span V (e : Set W)) → (Y : Set K) ⊆ V := by
    intro V hV z hz
    simp only [hYDef, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨g, hg, j, hj, rfl⟩ := hz
    exact coeff_mem_of_mem_span he (y g) (hy g hg).symm (hV g hg) j hj
  have hint : ∀ j ∈ e, IsIntegral (Subring.closure s) (x j) := by
    intro j hj
    have hmem : x j ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) := by
      rw [Subring.mem_iInf]
      rintro ⟨V, hV⟩
      have hAlgMapMem : ∀ a, algebraMap Ω K a ∈ V := fun a => hV (Or.inl ⟨a, rfl⟩)
      have hG : ∀ g ∈ G, g ∈ span V (e : Set W) := by
        intro g hg
        rw [← hy g hg]
        refine sum_smul_mem_span fun j hj => hV (Or.inr ?_)
        simp only [hYDef, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image]
        exact ⟨g, hg, j, hj, rfl⟩
      have hwV : w ∈ span V (e : Set W) := Submodule.span_le.mpr (fun g hg => hG g hg) (hw V hAlgMapMem)
      exact coeff_mem_of_mem_span he x hx.symm hwV j hj
    rw [iInf_valuationSubring_superset] at hmem
    exact hmem
  have hp : ∀ j, ∃ p : Polynomial (Subring.closure s), j ∈ e →
      p.Monic ∧ Polynomial.aeval (x j) p = 0 := fun j => by
    by_cases hj : j ∈ e
    · obtain ⟨p, hm, hpx⟩ := hint j hj
      exact ⟨p, fun _ => ⟨hm, by rw [Polynomial.aeval_def]; exact hpx⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose p hp using hp
  have hFinsetExists : ∀ r : K, ∃ A : Finset Ω, r ∈ Subring.closure s → ∀ V : ValuationSubring K,
      (Y : Set K) ⊆ V → ∀ c ∈ V, (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c * r ∈ V := by
    intro r
    by_cases hr : r ∈ Subring.closure s
    · have hr' : r ∈ Algebra.adjoin Ω (Y : Set K) := by
        rw [Algebra.mem_adjoin_iff]
        exact hr
      obtain ⟨A, hA⟩ := exists_denominator_bound_adjoin Ω _ r hr'
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => (hr h).elim⟩
  choose Af hAAux5 using hFinsetExists
  refine ⟨e.biUnion fun j => (p j).support.biUnion fun i => Af ((p j).coeff i : K), ?_⟩
  intro V c hc hAlgMem11 hSpanMem
  have hY := hYSub V hSpanMem
  have hcx : ∀ j ∈ e, c * x j ∈ V := by
    intro j hj
    obtain ⟨hm, hpx⟩ := hp j hj
    refine mul_root_mem_of_monic V _ (p j) hm (x j) c hpx hc fun i => ?_
    by_cases hi : i ∈ (p j).support
    · exact hAAux5 _ ((p j).coeff i).2 V hY c hc fun a ha =>
        hAlgMem11 a (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨i, hi, ha⟩⟩)
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  have hsum : ∑ j ∈ e, (c * x j) • j ∈ span V (e : Set W) := sum_smul_mem_span hcx
  rw [← hx, Finset.smul_sum]
  simp_rw [smul_smul]
  exact Submodule.span_mono (Finset.coe_subset.mpr heG) hsum

end uniform_scaling_into_local_span

theorem uniform_scaling_into_local_span : BoundedFibersStatement := by
  intro Ω K W _ _ _ _ _ G w hw
  classical
  have hA : ∀ e : Finset W, ∃ A : Finset Ω, e ⊆ G → LinearIndepOn K id (e : Set W) →
      (∀ g ∈ G, g ∈ Submodule.span K (e : Set W)) → ∀ (V : ValuationSubring K) (c : K), c ∈ V →
        (∀ a ∈ A, c * algebraMap Ω K a ∈ V) →
          (∀ g ∈ G, g ∈ Submodule.span V (e : Set W)) → c • w ∈ unitSubmodule G V := by
    intro e
    by_cases h : e ⊆ G ∧ LinearIndepOn K id (e : Set W) ∧
        ∀ g ∈ G, g ∈ Submodule.span K (e : Set W)
    · obtain ⟨A, hA⟩ := uniform_scaling_into_local_span.exists_finset_smul_mem_shift Ω G e w h.1 h.2.1 h.2.2 hw
      exact ⟨A, fun _ _ _ => hA⟩
    · exact ⟨∅, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose Af hAAux5 using hA
  refine ⟨G.powerset.biUnion Af, fun V c hc hAlgMem11 => ?_⟩
  obtain ⟨e, heG, he, hSpan49⟩ := uniform_scaling_into_local_span.exists_independent_subset_spanning V G
  exact hAAux5 e heG he (fun g hg => uniform_scaling_into_local_span.mem_span_field_of_mem_span_valuation (hSpan49 g hg)) V c hc
    (fun a ha => hAlgMem11 a (Finset.mem_biUnion.mpr ⟨e, Finset.mem_powerset.mpr heG, ha⟩)) hSpan49

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
