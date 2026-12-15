/- Reading edition
Constructs the characteristic-zero field of punctured-neighborhood germs of functions
meromorphic at zero, defines its analytic valuation subring and evaluation homomorphism at
zero, and proves the germ structure is nonempty.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthWiring

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace meromorphic_germ_field_exists

def MeromorphicGerm : Subring (Germ (𝓝[≠] (0 : ℂ)) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 0, Germ.coe_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  zero_mem' := ⟨0, MeromorphicAt.const 0 0, Germ.coe_zero⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

theorem mem_meromorphicGerm_iff (g : Germ (𝓝[≠] (0 : ℂ)) ℂ) :
    g ∈ MeromorphicGerm ↔ ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g :=
  Iff.rfl

theorem eventually_ne_zero_of_germ_ne_zero2 {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd ((Germ.coe_eq.2 (h0 : f =ᶠ[𝓝[≠] (0 : ℂ)] 0)).trans Germ.coe_zero) h
  · exact h0

instance : Inv MeromorphicGerm :=
  ⟨fun x => ⟨x.1⁻¹, by
    obtain ⟨f, hf, h⟩ := (mem_meromorphicGerm_iff _).1 x.2
    exact ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, h]⟩⟩⟩

theorem coe_inv_meromorphicGerm (x : MeromorphicGerm) : (x⁻¹).1 = x.1⁻¹ := rfl

theorem rep_eventually_ne_zero (a : MeromorphicGerm) (ha : a ≠ 0) {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = a.1) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
  eventually_ne_zero_of_germ_ne_zero2 hf (by rw [h]; exact fun h' => ha (Subtype.ext h'))

instance : Field MeromorphicGerm where
  __ := (inferInstance : CommRing MeromorphicGerm)
  inv := fun x => x⁻¹
  exists_pair_ne := ⟨0, 1, fun h =>
    zero_ne_one (congrArg Subtype.val h : (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1)⟩
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, hf, h⟩ := (mem_meromorphicGerm_iff _).1 a.2
    apply Subtype.ext
    show a.1 * a.1⁻¹ = 1
    rw [← h, ← Germ.coe_inv, ← Germ.coe_mul, ← Germ.coe_one]
    apply Germ.coe_eq.2
    filter_upwards [rep_eventually_ne_zero a ha hf h] with z hz
    simp [hz]
  inv_zero := by
    apply Subtype.ext
    show (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ)⁻¹ = 0
    rw [← Germ.coe_zero, ← Germ.coe_inv]
    exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharZero MeromorphicGerm := by
  refine charZero_of_inj_zero fun n hn => ?_
  have h2 : (n : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 := congrArg Subtype.val hn
  rw [← Germ.natCast_def] at h2
  have h3 : ((n : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((0 : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := h2
  exact_mod_cast Germ.const_inj.1 h3

def AnalyticGermRing2 : ValuationSubring MeromorphicGerm where
  carrier := {a | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)}
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f * g, hf.mul hg, by rw [Germ.coe_mul, ← ha, ← hb]; rfl⟩
  one_mem' := ⟨1, analyticAt_const, Germ.coe_one.symm⟩
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f + g, hf.add hg, by rw [Germ.coe_add, ← ha, ← hb]; rfl⟩
  zero_mem' := ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
  neg_mem' := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨-f, hf.neg, by rw [Germ.coe_neg, ← ha]; rfl⟩
  mem_or_inv_mem' := by
    intro a
    obtain ⟨f, hf, h⟩ := (mem_meromorphicGerm_iff _).1 a.2
    by_cases ha : a = 0
    · left
      rw [ha]
      exact ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
    have hOrder := rep_eventually_ne_zero a ha hf h
    have htop : meromorphicOrderAt f 0 ≠ ⊤ := fun ht =>
      ((hOrder.and (meromorphicOrderAt_eq_top_iff.1 ht)).exists).elim fun z hz => hz.1 hz.2
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    rcases le_or_gt 0 n with hnSign | hnSign
    · left
      lift n to ℕ using hnSign
      refine ⟨fun z => z ^ n * g z, (analyticAt_id.pow n).mul hg, ?_⟩
      rw [← h]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      rw [hz]
      simp
    · right
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      refine ⟨fun z => z ^ m * (g z)⁻¹, (analyticAt_id.pow m).mul (hg.inv hg0), ?_⟩
      show a.1⁻¹ = _
      rw [← h, ← Germ.coe_inv]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      simp only [Pi.inv_apply, hz, sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, mul_inv,
        inv_inv]

theorem mem_analyticGermRing_iff (a : MeromorphicGerm) :
    a ∈ AnalyticGermRing2 ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  Iff.rfl

theorem eq_at_zero_of_punctured_germ_eq {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g) : f 0 = g 0 := by
  have h1 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (Germ.coe_eq.1 h).symm
  exact tendsto_nhds_unique h1 h2

def evalZero2 (a : AnalyticGermRing2) : ℂ := ((mem_analyticGermRing_iff _).1 a.2).choose 0

theorem evalZero_eq (a : AnalyticGermRing2) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (h : (a : MeromorphicGerm).1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)) : evalZero2 a = f 0 := by
  have hs := ((mem_analyticGermRing_iff _).1 a.2).choose_spec
  exact eq_at_zero_of_punctured_germ_eq hs.1 hf (hs.2.symm.trans h)

def ev : AnalyticGermRing2 →+* ℂ where
  toFun := evalZero2
  map_one' := evalZero_eq 1 1 analyticAt_const Germ.coe_one.symm
  map_mul' a b := by
    obtain ⟨f, hf, ha⟩ := (mem_analyticGermRing_iff _).1 a.2
    obtain ⟨g, hg, hb⟩ := (mem_analyticGermRing_iff _).1 b.2
    rw [evalZero_eq a f hf ha, evalZero_eq b g hg hb]
    exact evalZero_eq (a * b) (f * g) (hf.mul hg) (by rw [Germ.coe_mul, ← ha, ← hb]; rfl)
  map_zero' := evalZero_eq 0 0 analyticAt_const Germ.coe_zero.symm
  map_add' a b := by
    obtain ⟨f, hf, ha⟩ := (mem_analyticGermRing_iff _).1 a.2
    obtain ⟨g, hg, hb⟩ := (mem_analyticGermRing_iff _).1 b.2
    rw [evalZero_eq a f hf ha, evalZero_eq b g hg hb]
    exact evalZero_eq (a + b) (f + g) (hf.add hg) (by rw [Germ.coe_add, ← ha, ← hb]; rfl)

theorem id_germ_ne_zero : (⟨(id : ℂ → ℂ), id, MeromorphicAt.id 0, rfl⟩ : MeromorphicGerm) ≠ 0 := by
  intro h
  have h1 : (id : ℂ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
    Germ.coe_eq.1 ((congrArg Subtype.val h).trans Germ.coe_zero.symm)
  obtain ⟨z, hzMem, hz2⟩ := (h1.and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact hz2 (by simpa using hzMem)

end meromorphic_germ_field_exists

theorem meromorphic_germ_field_exists : MeromorphicGermFieldExists :=
  ⟨{ K := meromorphic_germ_field_exists.MeromorphicGerm
     field := inferInstance
     char := inferInstance
     ι := meromorphic_germ_field_exists.MeromorphicGerm.subtype
     range := fun f => by
       constructor
       · rintro ⟨a, ha⟩
         obtain ⟨g, hg, h⟩ := (meromorphic_germ_field_exists.mem_meromorphicGerm_iff _).1 a.2
         exact hg.congr (Germ.coe_eq.1 (h.trans ha))
       · intro hf
         exact ⟨⟨(f : Germ (𝓝[≠] (0 : ℂ)) ℂ), f, hf, rfl⟩, rfl⟩
     O := meromorphic_germ_field_exists.AnalyticGermRing2
     mem := fun a => Iff.rfl
     s := Units.mk0 _ meromorphic_germ_field_exists.id_germ_ne_zero
     coord := rfl
     ev := meromorphic_germ_field_exists.ev
     value := fun a f hf h => meromorphic_germ_field_exists.evalZero_eq a f hf h }⟩

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
