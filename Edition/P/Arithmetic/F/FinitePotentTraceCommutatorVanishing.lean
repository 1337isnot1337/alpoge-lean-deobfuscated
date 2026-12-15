/- Reading edition
Develops a generalized trace for finite-rank endomorphisms, proving additivity and
cyclicity, then combines projection constructions with these rules to show the trace of a
compressed commutator of commuting operators vanishes.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace FinitePotentTrace

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def IsFiniteRank (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem IsFiniteRank.mul_left2 {x y : Module.End k V} (hy : IsFiniteRank y) : IsFiniteRank (x * y) := by
  unfold IsFiniteRank at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem IsFiniteRank.mul_right2 {x y : Module.End k V} (hx : IsFiniteRank x) : IsFiniteRank (x * y) := by
  unfold IsFiniteRank at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem IsFiniteRank.add {x y : Module.End k V} (hx : IsFiniteRank x) (hy : IsFiniteRank y) :
    IsFiniteRank (x + y) := by
  unfold IsFiniteRank at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem IsFiniteRank.neg2 {x : Module.End k V} (hx : IsFiniteRank x) : IsFiniteRank (-x) := by
  unfold IsFiniteRank at *
  rw [LinearMap.range_neg]
  exact hx

private theorem IsFiniteRank.sub2 {x y : Module.End k V} (hx : IsFiniteRank x) (hy : IsFiniteRank y) :
    IsFiniteRank (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg2

private theorem finiteRank_sandwich {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    IsFiniteRank (z * f * q) := by
  unfold IsFiniteRank
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem trace_eq_restrict_of_range_le (hT : PotentTraceRestriction) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    potentTrace x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem trace_add2 (hT : PotentTraceRestriction) {x y : Module.End k V} (hx : IsFiniteRank x) (hy : IsFiniteRank y) :
    potentTrace (x + y) = potentTrace x + potentTrace y := by
  unfold IsFiniteRank at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [trace_eq_restrict_of_range_le hT _ hxy, trace_eq_restrict_of_range_le hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    trace_eq_restrict_of_range_le hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem trace_neg2 (hT : PotentTraceRestriction) {x : Module.End k V} (hx : IsFiniteRank x) :
    potentTrace (-x) = -potentTrace x := by
  unfold IsFiniteRank at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [trace_eq_restrict_of_range_le hT _ hn, trace_eq_restrict_of_range_le hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem trace_sub2 (hT : PotentTraceRestriction) {x y : Module.End k V} (hx : IsFiniteRank x) (hy : IsFiniteRank y) :
    potentTrace (x - y) = potentTrace x - potentTrace y := by
  rw [sub_eq_add_neg, trace_add2 hT hx hy.neg2, trace_neg2 hT hy, ← sub_eq_add_neg]

private theorem trace_mul_comm2 (hT : PotentTraceRestriction) {x y : Module.End k V} (hy : IsFiniteRank y) :
    potentTrace (x * y) = potentTrace (y * x) := by
  unfold IsFiniteRank at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [trace_eq_restrict_of_range_le hT _ h1, trace_eq_restrict_of_range_le hT _ h2]
  let Y : ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) →ₗ[k] ↥(LinearMap.range y) :=
    (y.domRestrict _).codRestrict _ (fun v => LinearMap.mem_range_self y v)
  let X : ↥(LinearMap.range y) →ₗ[k] ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) :=
    (x.domRestrict _).codRestrict _ (fun v => Submodule.mem_sup_right (Submodule.mem_map_of_mem v.2))
  have e1 : (x * y).restrict (p := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (q := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (fun v _ => h1 (LinearMap.mem_range_self (x * y) v)) = X ∘ₗ Y := rfl
  have e2 : (y * x).restrict (p := LinearMap.range y) (q := LinearMap.range y)
      (fun v _ => h2 (LinearMap.mem_range_self (y * x) v)) = Y ∘ₗ X := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

private theorem commutator_finiteRank_trace_zero (hT : PotentTraceRestriction) {x y : Module.End k V}
    (h : IsFiniteRank x ∨ IsFiniteRank y) :
    IsFiniteRank (x * y - y * x) ∧ potentTrace (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.mul_right2.sub2 hx.mul_left2, ?_⟩
    rw [trace_sub2 hT hx.mul_right2 hx.mul_left2, trace_mul_comm2 hT (x := y) hx, sub_self]
  · refine ⟨hy.mul_left2.sub2 hy.mul_right2, ?_⟩
    rw [trace_sub2 hT hy.mul_left2 hy.mul_right2, trace_mul_comm2 hT hy, sub_self]

private theorem trace_eq_trace_mul_proj (hT : PotentTraceRestriction) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : IsFiniteRank (φ * p)) :
    IsFinitePotent φ ∧ potentTrace φ = potentTrace (φ * p) := by
  unfold IsFiniteRank at hr
  have hRangeSub : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have hRangeInv : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (hRangeSub u hu)]⟩
  have hSqRange : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 hRangeInv hr hSqRange
  refine ⟨h1, h2.trans ?_⟩
  rw [trace_eq_restrict_of_range_le hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (hRangeSub _ u.2)]

private theorem isCompl_inf_complement_sup {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have hDMem : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have hDZero : d = 0 := Submodule.disjoint_def.1 hD.disjoint d hDMem hd
    subst hDZero
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hWitness : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 hWitness
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : b ∈ A ⊓ B ⊔ X := by rw [hX.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.1 hb'
    have hxB : x ∈ B := by
      have : x = (c + x) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hb hc.2
    have : a + (c + x) + d = (a + c) + (x + d) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem _ ha hc.1)
      (Submodule.add_mem_sup ⟨hxB, hx⟩ hd)

private theorem exists_projections_sum_finite_rank (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ IsFiniteRank (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := isCompl_inf_complement_sup hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    isCompl_inf_complement_sup (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v hWitness => Submodule.projection_apply_left hA ⟨v, hWitness⟩,
    Submodule.projection_apply_mem hB, fun v hWitness => Submodule.projection_apply_left hB ⟨v, hWitness⟩, ?_⟩
  unfold IsFiniteRank
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have hWitness := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, hVEq⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, hVEq, hWitness]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have hProjB : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have hProjSum : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, hProjB, htd]
    abel
  rw [hProjSum]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem compressed_commutator_trace_zero (hT : PotentTraceRestriction) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (htgt : t * g * t = g * t)
    (hε : IsFiniteRank (e + t - 1)) :
    IsFiniteRank (e * f * e * g - e * g * e * f) ∧ potentTrace (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have hCommZero2 : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, htgt]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, hCommZero2, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := commutator_finiteRank_trace_zero hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.mul_right2)
  obtain ⟨r2, t2⟩ := commutator_finiteRank_trace_zero hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.mul_right2)
  obtain ⟨hCommF, hCommG⟩ := commutator_finiteRank_trace_zero hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.mul_right2)
  refine ⟨(r1.add r2.mul_right2).add hCommF, ?_⟩
  rw [trace_add2 hT (r1.add r2.mul_right2) hCommF, trace_add2 hT r1 r2.mul_right2, mul_neg_one,
    trace_neg2 hT r2, t1, t2, hCommG]
  simp

private theorem trace_compressed_commutator_eq (hT : PotentTraceRestriction) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (hfFiniteRank : IsFiniteRank ((p - e) * f * e)) (hgFiniteRank : IsFiniteRank ((p - e) * g * e))
    (hCommFiniteRank : IsFiniteRank (e * f * e * g - e * g * e * f)) :
    potentTrace ((p * f * p * g - p * g * p * f) * e) = potentTrace (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have hEAbsorb : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have hLeftCrossTerm : IsFiniteRank ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    hgFiniteRank.mul_left2.sub2 hgFiniteRank.mul_right2
  have c1 : potentTrace ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [trace_sub2 hT hgFiniteRank.mul_left2 hgFiniteRank.mul_right2, trace_mul_comm2 hT hgFiniteRank,
      ← trace_mul_comm2 hT (x := f * e) hgFiniteRank]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, hEAbsorb]
    rw [h1, h2, trace_mul_comm2 hT hgFiniteRank, sub_self]
  have hRightCrossTerm : IsFiniteRank (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    hfFiniteRank.mul_right2.sub2 hfFiniteRank.mul_left2
  have c2 : potentTrace (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [trace_sub2 hT hfFiniteRank.mul_right2 hfFiniteRank.mul_left2, trace_mul_comm2 hT (x := e * g) hfFiniteRank,
      ← trace_mul_comm2 hT (x := g * e) hfFiniteRank]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, hEAbsorb]
    rw [h1, h2, trace_mul_comm2 hT hfFiniteRank, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, hEAbsorb]
  obtain ⟨hCommPE, hCommPESnd⟩ := commutator_finiteRank_trace_zero hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl hfFiniteRank)
  rw [← h3] at hCommPE hCommPESnd
  have hCornerComm : IsFiniteRank ((e * f * e * g - e * g * e * f) * e) := hCommFiniteRank.mul_right2
  have c0 : potentTrace ((e * f * e * g - e * g * e * f) * e) = potentTrace (e * f * e * g - e * g * e * f) := by
    rw [← trace_mul_comm2 hT hCommFiniteRank]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, trace_add2 hT ((hCornerComm.add hLeftCrossTerm).add hRightCrossTerm) hCommPE, trace_add2 hT (hCornerComm.add hLeftCrossTerm) hRightCrossTerm,
    trace_add2 hT hCornerComm hLeftCrossTerm, c0, c1, c2, hCommPESnd]
  simp

end FinitePotentTrace

open FinitePotentTrace in
theorem trace_commutator_vanishes : TateCommutatorStep := by
  intro hT k V _ _ _ A B p f g hProj hpid _ _ hfB hgB hfg hWAux hNatDeg
  obtain ⟨hFDeg, _, hfA⟩ := hWAux
  obtain ⟨hGDeg, _, hgA⟩ := hNatDeg
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, hEProj, htSpec6, hEProperty, hEImage, hε⟩ := exists_projections_sum_finite_rank A B
  have hee : e * e = e := LinearMap.ext fun v => htSpec6 _ (hEProj v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (hEProj v)
  have hep : e * p = p := LinearMap.ext fun v => htSpec6 _ (hProj v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => hEImage _ (hfB _ (hEProperty v))
  have htgt : t * g * t = g * t := LinearMap.ext fun v => hEImage _ (hgB _ (hEProperty v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have hPSubEZero : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, htSpec6 a ha, sub_self]
  have hOffDiagF : IsFiniteRank ((1 - p) * f * p) := finiteRank_sandwich hkp hProj hfA
  have hOffDiagG : IsFiniteRank ((1 - p) * g * p) := finiteRank_sandwich hkp hProj hgA
  have hfFiniteRank : IsFiniteRank ((p - e) * f * e) := finiteRank_sandwich hPSubEZero hEProj hfA
  have hgFiniteRank : IsFiniteRank ((p - e) * g * e) := finiteRank_sandwich hPSubEZero hEProj hgA
  have hProjComm : IsFiniteRank ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact hOffDiagF.mul_left2.sub2 hOffDiagG.mul_left2
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (hProj _) (hProj _)
  show IsFinitePotent (p * f * p * g - p * g * p * f) ∧ potentTrace (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, hSpec⟩ := trace_eq_trace_mul_proj hT hpid hφA hProjComm
  refine ⟨hfin, ?_⟩
  have step : potentTrace ((p * f * p * g - p * g * p * f) * p) =
      potentTrace ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← trace_mul_comm2 hT (x := e) hProjComm]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨hCommFiniteRank, hCommZero2⟩ := compressed_commutator_trace_zero hT hfg' htf htgt hε
  rw [hSpec, step, trace_compressed_commutator_eq hT hee hep hfFiniteRank hgFiniteRank hCommFiniteRank, hCommZero2]

end ArithmeticCore.ValuedFunctionFields
