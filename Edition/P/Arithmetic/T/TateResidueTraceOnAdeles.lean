/- Reading edition
Builds integer projections, left multiplications and commutators on the adele space of a
function field, shows their commutators square to zero, and assembles a trace statement
for finite-potent operators from finite pole sets.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem exists_finiteDim_cover_of_le {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (hLe53 : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have hKerEq : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← hKerEq]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have hFinDim : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have hYMemInf : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B hLe53] at hYMemInf
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) hYMemInf
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem pointwise_pow_apply (C : ↥(repartitionSpace k F) →ₗ[k] ↥(repartitionSpace k F))
    (c : Place5 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : Place5 k F → F) P = c P ((v : Place5 k F → F) P)) (j : ℕ)
    (v : ↥(repartitionSpace k F)) (P : Place5 k F) :
    ((C ^ j) v : Place5 k F → F) P = (c P ^ j) ((v : Place5 k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem single_mem_adeles (P : Place5 k F) (w : F) :
    (Pi.single P w : Place5 k F → F) ∈ repartitionSpace k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra hNonzero
  exact hQ (by rw [Pi.single_eq_of_ne hNonzero]; exact Or.inl rfl)

private theorem pointwise_finitePotent_trace_sum (hT : PotentTraceRestriction) (C : ↥(repartitionSpace k F) →ₗ[k] ↥(repartitionSpace k F))
    (c : Place5 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : Place5 k F → F) P = c P ((v : Place5 k F → F) P))
    (S : Finset (Place5 k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, IsFinitePotent (c P)) :
    IsFinitePotent C ∧ potentTrace C = ∑ P ∈ S, potentTrace (c P) := by
  choose n hn using hP
  let m : Place5 k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let routeSpace : Place5 k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have hMEq : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have hRangeOnS : ∀ P ∈ S, routeSpace P = LinearMap.range (c P ^ m P) := fun P h => by simp [routeSpace, h]
  have hBotOffS : ∀ P ∉ S, routeSpace P = ⊥ := fun P h => by simp [routeSpace, h]
  have hFiniteDimOnS : ∀ P ∈ S, FiniteDimensional k ↥(routeSpace P) := fun P h => by
    rw [hRangeOnS P h, hMEq P h]; exact hn P h
  have hRouteInvariant : ∀ P, ∀ w ∈ routeSpace P, c P w ∈ routeSpace P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [hRangeOnS P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [hBotOffS P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(repartitionSpace k F) := (Submodule.pi Set.univ routeSpace).comap (repartitionSpace k F).subtype
  have hMemIff : ∀ v, v ∈ W ↔ ∀ P, (v : Place5 k F → F) P ∈ routeSpace P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v hWitness
    rw [hMemIff] at hWitness ⊢
    intro P
    rw [hC]
    exact hRouteInvariant P _ (hWitness P)
  have hMem155 : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [hMemIff]
    intro P
    rw [pointwise_pow_apply C c hC]
    by_cases h : P ∈ S
    · rw [hRangeOnS P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [hBotOffS P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(routeSpace P) := fun P => LinearMap.codRestrict (routeSpace P)
    ((LinearMap.proj P).comp ((repartitionSpace k F).subtype.comp W.subtype)) (fun v => (hMemIff v.1).1 v.2 P)
  have hSingleMemW : ∀ P (w : ↥(routeSpace P)), (⟨Pi.single P (w : F), single_mem_adeles P w⟩ : ↥(repartitionSpace k F)) ∈ W := by
    intro P w
    rw [hMemIff]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (routeSpace Q).zero_mem
  let ι : ∀ P, ↥(routeSpace P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (repartitionSpace k F) ((LinearMap.single k (fun _ : Place5 k F => F) P).comp
      (routeSpace P).subtype) (fun w => single_mem_adeles P w)) (fun w => hSingleMemW P w)
  have hIotaSingle : ∀ P (w : ↥(routeSpace P)), (((ι P w : ↥(repartitionSpace k F))) : Place5 k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have hProjApply : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(repartitionSpace k F)) : Place5 k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, hIotaSingle, hProjApply]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (hMemIff v.1).1 v.2 Q
      rw [hBotOffS Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(routeSpace (P : Place5 k F)) := fun P => hFiniteDimOnS P.1 P.2
  have hWFiniteDim : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, hInvariant⟩ := hT k _ C W _ hinv hWFiniteDim hMem155
  refine ⟨hfin, hInvariant.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := hFiniteDimOnS P hP
  rw [LinearMap.trace_comp_comm']
  have hPowMem11 : ∀ w, (c P ^ m P) w ∈ routeSpace P := by
    intro w; rw [hRangeOnS P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (routeSpace P) (m P) (hRouteInvariant P) (hFiniteDimOnS P hP) hPowMem11).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(repartitionSpace k F)))) : Place5 k F → F) P = c P w
  rw [hC, hIotaSingle, Pi.single_eq_same]

private def integerSubmodule (P : Place5 k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.algebraMapMem c) ha

private noncomputable def integerProjection (P : Place5 k F) : F →ₗ[k] F :=
  (integerSubmodule P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (integerSubmodule P)).choose_spec

private theorem integerProjection_mem (P : Place5 k F) (v : F) : integerProjection P v ∈ P.R := by
  simp only [integerProjection]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (integerSubmodule P)).choose_spec v).2

private theorem integerProjection_of_mem (P : Place5 k F) {v : F} (hWitness : v ∈ P.R) : integerProjection P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (integerSubmodule P)).choose_spec
    ⟨v, show v ∈ integerSubmodule P from hWitness⟩
  simpa [integerProjection] using congrArg Subtype.val this

private theorem mem_adeles_of_finite_poles {α : Place5 k F → F}
    (h : {P : Place5 k F | ¬ P.OrderAtLeast3 0 (α P)}.Finite) : α ∈ repartitionSpace k F :=
  Submodule.subset_span h

private theorem mem_constant_iff {α : Place5 k F → F} : α ∈ diagonalSubmodule k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [diagonalSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def integralAdeles : Submodule k (Place5 k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.algebraMapMem c) (hα P)

section TameRamification

variable [IsCurveFunctionField k F]


private theorem finite_poles4 (hDataZ : orderFiniteSupport) (c : F) :
    {P : Place5 k F | ¬ P.OrderAtLeast3 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (hDataZ k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem mul_mem8 (hM : OrderMul) (hDataZ : orderFiniteSupport) (c : F) {α : Place5 k F → F}
    (hα : α ∈ repartitionSpace k F) : (fun P => c * α P) ∈ repartitionSpace k F := by
  have h : repartitionSpace k F ≤ (repartitionSpace k F).comap
      (LinearMap.pi fun P : Place5 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine mem_adeles_of_finite_poles (((finite_poles4 hDataZ c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.bounded_mul67 hM h.1 h.2)
  exact h hα

private noncomputable def adeleIntegerProjection (hR : memRingIffUpperTail) : ↥(repartitionSpace k F) →ₗ[k] ↥(repartitionSpace k F) :=
  (LinearMap.pi fun P : Place5 k F => integerProjection P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    mem_adeles_of_finite_poles (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (integerProjection_mem P _)))

private noncomputable def adeleMulLeft (hM : OrderMul) (hDataZ : orderFiniteSupport) (c : F) :
    ↥(repartitionSpace k F) →ₗ[k] ↥(repartitionSpace k F) :=
  (LinearMap.pi fun P : Place5 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => mul_mem8 hM hDataZ c hα


private def divisorAdeles (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (E : Divisor2 k F) :
    Submodule k (Place5 k F → F) where
  carrier := {α | ∀ P, P.OrderAtLeast3 (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.OrderAtLeast3 _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (hα P)


private noncomputable def riemannRochToAdeles (hI : memRRSpaceIff) (E : Divisor2 k F) :
    ↥(riemannRochSpace2 k E) →ₗ[k] ↥(repartitionSpace k F) :=
  LinearMap.codRestrict (repartitionSpace k F) (LinearMap.pi fun _ : Place5 k F => (riemannRochSpace2 k E).subtype)
    fun h => mem_adeles_of_finite_poles (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have hEZero : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [hEZero, neg_zero] at this
      exact hP this)


private theorem adeleIntegerProjection_apply (hR : memRingIffUpperTail) (v : ↥(repartitionSpace k F)) (P : Place5 k F) :
    ((adeleIntegerProjection hR v : ↥(repartitionSpace k F)) : Place5 k F → F) P = integerProjection P ((v : Place5 k F → F) P) :=
  rfl

private theorem adeleMulLeft_apply (hM : OrderMul) (hDataZ : orderFiniteSupport) (c : F) (v : ↥(repartitionSpace k F))
    (P : Place5 k F) :
    ((adeleMulLeft hM hDataZ c v : ↥(repartitionSpace k F)) : Place5 k F → F) P = c * (v : Place5 k F → F) P :=
  rfl

private theorem zeroDivisorAdeles_le_integral (hR : memRingIffUpperTail) :
    boundedRepartitions (0 : Divisor2 k F) ≤ (integralAdeles : Submodule k (Place5 k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem integralAdeles_le_adeles (hR : memRingIffUpperTail) :
    (integralAdeles : Submodule k (Place5 k F → F)) ≤ repartitionSpace k F :=
  fun _ hα => mem_adeles_of_finite_poles (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem pole_order_eq_max (hDataZ : orderFiniteSupport) (c : F) (P : Place5 k F) :
    poleDivisor2 k c P = max 0 (-(P.order3 c)) := by
  unfold poleDivisor2
  refine Divisor2.assemble_apply _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [Place5.valuation_order_zero]
  · exact (hDataZ k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem mem_range_of_bounded_diagonal (hI : memRRSpaceIff) (E : Divisor2 k F) {v : ↥(repartitionSpace k F)}
    (hWitness : ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) ((v : Place5 k F → F) P)) (hd : (v : Place5 k F → F) ∈ diagonalSubmodule k F) :
    v ∈ LinearMap.range (riemannRochToAdeles hI E) := by
  obtain ⟨h, hh⟩ := mem_constant_iff.mp hd
  have hL : h ∈ riemannRochSpace2 k E := (hI k F E h).mpr fun P => hh P ▸ hWitness P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem adeleMulLeft_mem_diagonal (hM : OrderMul) (hDataZ : orderFiniteSupport) (c : F) {v : ↥(repartitionSpace k F)}
    (hWitness : (v : Place5 k F → F) ∈ diagonalSubmodule k F) :
    ((adeleMulLeft hM hDataZ c v : ↥(repartitionSpace k F)) : Place5 k F → F) ∈ diagonalSubmodule k F := by
  obtain ⟨h, hh⟩ := mem_constant_iff.mp hWitness
  exact mem_constant_iff.mpr ⟨c * h, fun P => by rw [adeleMulLeft_apply, hh P]⟩

private theorem exists_finite_complement_mulLeft (hI : memRRSpaceIff) (hF : rrSpaceFiniteDim) (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hR : memRingIffUpperTail) (hDataZ : orderFiniteSupport) (c : F)
    (hQ : FiniteDimensional k (↥(repartitionSpace k F) ⧸ ((integralAdeles : Submodule k (Place5 k F → F)).comap
      (repartitionSpace k F).subtype ⊔ (diagonalSubmodule k F).comap (repartitionSpace k F).subtype))) :
    ∃ W : Submodule k ↥(repartitionSpace k F), FiniteDimensional k W ∧
      ∀ a ∈ (integralAdeles : Submodule k (Place5 k F → F)).comap (repartitionSpace k F).subtype,
        adeleMulLeft hM hDataZ c a ∈ (integralAdeles : Submodule k (Place5 k F → F)).comap (repartitionSpace k F).subtype ⊔ W := by
  have hE : ∀ P, poleDivisor2 k c P = max 0 (-(P.order3 c)) := pole_order_eq_max hDataZ c
  let X := (divisorAdeles hM hA hC (poleDivisor2 k c)).comap (repartitionSpace k F).subtype
  have hLe53 : (integralAdeles : Submodule k (Place5 k F → F)).comap (repartitionSpace k F).subtype ≤ X := by
    intro v hWitness
    have hv' : ∀ P : Place5 k F, (v : Place5 k F → F) P ∈ P.R := hWitness
    show ∀ P : Place5 k F, P.OrderAtLeast3 (-(poleDivisor2 k c P)) ((v : Place5 k F → F) P)
    intro P
    exact P.bounded_mono232 (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (poleDivisor2 k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (diagonalSubmodule k F).comap (repartitionSpace k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (riemannRochToAdeles hI (poleDivisor2 k c)))
      fun v hWitness => mem_range_of_bounded_diagonal hI _ hWitness.1 hWitness.2
  obtain ⟨W, hW, hSubsetW⟩ := exists_finiteDim_cover_of_le _ _ X hLe53 hQ hXB
  refine ⟨W, hW, fun a ha => hSubsetW ?_⟩
  have ha' : ∀ P : Place5 k F, (a : Place5 k F → F) P ∈ P.R := ha
  show ∀ P : Place5 k F, P.OrderAtLeast3 (-(poleDivisor2 k c P)) (c * (a : Place5 k F → F) P)
  intro P
  have h := P.bounded_mul67 hM (Or.inr le_rfl : P.OrderAtLeast3 (P.order3 c) c) ((hR k F P _).mp (ha' P))
  refine P.bounded_mono232 ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.order3 c))
  omega

private noncomputable def integerCommutator (P : Place5 k F) (f g : F) : F →ₗ[k] F :=
  integerProjection P ∘ₗ LinearMap.mulLeft k f ∘ₗ integerProjection P ∘ₗ LinearMap.mulLeft k g -
    integerProjection P ∘ₗ LinearMap.mulLeft k g ∘ₗ integerProjection P ∘ₗ LinearMap.mulLeft k f

omit [IsCurveFunctionField k F] in
private theorem integerCommutator_mem (P : Place5 k F) (f g u : F) : integerCommutator P f g u ∈ P.R := by
  simp only [integerCommutator, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (integerProjection_mem P _) (integerProjection_mem P _)

omit [IsCurveFunctionField k F] in
private theorem integerCommutator_eq_zero_of_integral (P : Place5 k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : integerCommutator P f g u = 0 := by
  simp only [integerCommutator, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [integerProjection_of_mem P (mul_mem hg hu), integerProjection_of_mem P (mul_mem hf (mul_mem hg hu)),
    integerProjection_of_mem P (mul_mem hf hu), integerProjection_of_mem P (mul_mem hg (mul_mem hf hu))]
  ring

omit [IsCurveFunctionField k F] in
private theorem integerCommutator_sq_eq_zero (P : Place5 k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    integerCommutator P f g * integerCommutator P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact integerCommutator_eq_zero_of_integral P hf hg (integerCommutator_mem P f g v)

omit [IsCurveFunctionField k F] in
private theorem finiteTrace_eq_zero_of_sq_zero (hT : PotentTraceRestriction) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    potentTrace φ = 0 := by
  have hMem155 : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v hWitness => by
    rw [Submodule.mem_bot] at hWitness ⊢
    rw [hWitness, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance hMem155).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end TameRamification

theorem residue_trace_of_finite_poles : orderFiniteSupport → ResidueTheoremStep := by
  intro hDataZ hV hL hT fibreInterpInt _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(repartitionSpace k F) :=
    (integralAdeles : Submodule k (Place5 k F → F)).comap (repartitionSpace k F).subtype
  let B : Submodule k ↥(repartitionSpace k F) := (diagonalSubmodule k F).comap (repartitionSpace k F).subtype
  let π := adeleIntegerProjection (k := k) (F := F) hR
  let mF := adeleMulLeft (k := k) hM hDataZ f
  let projection := adeleMulLeft (k := k) hM hDataZ Φ.x
  have hProjMem : ∀ v, π v ∈ A := fun v P => integerProjection_mem P _
  have hPiFixesA : ∀ v ∈ A, π v = v := fun v hWitness => Subtype.ext (funext fun P => integerProjection_of_mem P (hWitness P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (riemannRochToAdeles hI (0 : Divisor2 k F)))
      fun v hWitness => mem_range_of_bounded_diagonal hI _ (fun P => by simpa using (hR k F P _).mp (hWitness.1 P)) hWitness.2
  obtain ⟨γ, hγ⟩ := fibreInterpInt k F
  have hBaseMem := (hγ 0).1
  have hle : Submodule.comap (repartitionSpace k F).subtype (boundedRepartitions (0 : Divisor2 k F) ⊔ diagonalSubmodule k F) ≤ A ⊔ B := by
    intro v hWitness
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hWitness
    have ha' : a ∈ (integralAdeles : Submodule k (Place5 k F → F)) := zeroDivisorAdeles_le_integral hR ha
    have hAMem : a ∈ repartitionSpace k F := integralAdeles_le_adeles hR ha'
    have hBMem : b ∈ repartitionSpace k F := by
      have hb' : b = (v : Place5 k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 hAMem
    exact Submodule.mem_sup.mpr ⟨⟨a, hAMem⟩, ha', ⟨b, hBMem⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(repartitionSpace k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v hWitness => hle hWitness)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ projection = projection ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [adeleMulLeft_apply, adeleMulLeft_apply, adeleMulLeft_apply, adeleMulLeft_apply]
    ring)
  obtain ⟨-, hCommute⟩ := hV k ↥(repartitionSpace k F) A B π mF projection hProjMem hPiFixesA hAB hQ
    (fun _ hWitness => adeleMulLeft_mem_diagonal hM hDataZ f hWitness) (fun _ hWitness => adeleMulLeft_mem_diagonal hM hDataZ Φ.x hWitness) hcomm
    (exists_finite_complement_mulLeft hI hF hM hA hC hR hDataZ f hQ) (exists_finite_complement_mulLeft hI hF hM hA hC hR hDataZ Φ.x hQ)
  have hCommApply : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ projection - π ∘ₗ projection ∘ₗ π ∘ₗ mF) v : Place5 k F → F) P =
      integerCommutator P f Φ.x ((v : Place5 k F → F) P) := fun _ _ => rfl
  have hfin := (finite_poles4 (k := k) hDataZ f).union (finite_poles4 (k := k) hDataZ Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, potentTrace (integerCommutator P f Φ.x) = Φ.residue4 P f := fun P => by
    have h := (hL k F Φ P f Φ.x (integerProjection P) (integerProjection_mem P) fun _ hWitness => integerProjection_of_mem P hWitness).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := pointwise_finitePotent_trace_sum hT _ (fun P => integerCommutator P f Φ.x) hCommApply hfin.toFinset
    (fun P hP => integerCommutator_sq_eq_zero P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (integerProjection P) (integerProjection_mem P) fun _ hWitness => integerProjection_of_mem P hWitness).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact finiteTrace_eq_zero_of_sq_zero hT _ (integerCommutator_sq_eq_zero P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.residue4 P f
        = ∑ P ∈ hfin.toFinset, potentTrace (integerCommutator P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = potentTrace (π ∘ₗ mF ∘ₗ π ∘ₗ projection - π ∘ₗ projection ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := hCommute

end ArithmeticCore.ValuedFunctionFields
