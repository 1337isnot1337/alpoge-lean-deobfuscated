/- Reading edition
Builds Taylor-type ring homomorphisms and transport matrices from commuting derivations
and a flat connection, using divided-power series. Proves their derivative formulas,
behaviour at zero, compatibility with subrings, and composition rules.
-/

import P.PureShimura.D.DividedPowerSeriesSummation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.IsPrimrecBoundedIndex
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def generated_app (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem count_exponentList (I : Fin m → ℕ) (j : Fin m) : (generated_app I).count j = I j := by
  rw [generated_app, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def scale2 (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((generated_app I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem tensorPow_zero : scale2 D 0 = 1 := by
  rw [scale2, show generated_app 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem tensorPow_add_single (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : scale2 D (I + Pi.single j 1) = scale2 D I * D j := by
  rw [scale2, ((List.perm_iff_count (l₂ := generated_app I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [count_exponentList, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [scale2]
namespace AdicSummationData
variable (F : AdicSummationData A) {F' : AdicSummationData A'} (u : Fin m → A) (l : W →+ A) {δ : right2 A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (scale2 D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def IsCompatibleDerivation (δ : right2 A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem derivative_compatible : F.hOrderAux.IsCompatibleDerivation derivative5 := ⟨derivative_C2 _, F.partialX_preserves_J⟩
theorem C_mem_graph_constantCoeff (a : A) : (C a, a) ∈ inducedMap constantCoeff := constantCoeff_C a
theorem snd_eq_of_fst_eq {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.eq_zero_of_zero_mem_ev (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem taylor_zero2 (w : W) : F.T D 0 l w = l w := (F.S_zero _).trans (by rw [tensorPow_zero]; rfl)
variable {F u l}
theorem T_mem_of_compatible {Γ : Subring (A × A')} (c : F.approxClosure F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem derivation_T_apply (h : ∀ i j, Commute (D i) (D j)) (r : F.IsCompatibleDerivation δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (scale2 D I w) = scale2 D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.derivation_S u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (scale2 D I w))) = ∑ j, α j • (fun I => l (scale2 D I (D j w))) - ∑ c, β c • fun I => l' c (scale2 D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, tensorPow_add_single h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def signMatrix (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem linear_mem_constantCoeff (i : Fin m) : (signMatrix u i, (0 : Fin m → A) i) ∈ inducedMap constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem linear_mem_ev (i : Fin m) : (signMatrix u i, u i) ∈ F.ev := by simpa [signMatrix] using mul_mem (F.C_mem_ev (u i)) F.X_mem_ev
theorem partialX_scaledX (i : Fin m) : derivative5 (signMatrix u i) = C (u i) := by rw [signMatrix, derivative5.leibniz, derivative_C2, partialX_X]; simp
variable (F u l) in
theorem exists_taylor_series (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    derivative5 (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.hOrderAux.T D (signMatrix u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (T_mem_of_compatible F.constantCoeff_compat linear_mem_constantCoeff (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => C_mem_graph_constantCoeff _) w) (F.taylor_zero2 l w), T_mem_of_compatible F.ev_compat linear_mem_ev (fun _ => F.C_mem_ev _) w,
    (derivation_T_apply h F.derivative_compatible (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (derivative_C2 _).trans (by simp)) w).trans (by
      simp only [partialX_scaledX, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end AdicSummationData

structure natSmulCancels (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → right2 R
  B : Fin m → Matrix n n R
  stabilizer_proj_eq_of_cond_indep : ∀ i j f, d i (d j f) = d j (d i f)
  hgIntegrable : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace natSmulCancels
open AdicSummationData
variable (a : natSmulCancels R n m) (F : AdicSummationData A) {F' : AdicSummationData A'} (x : R →+* A) (u : Fin m → A) {δ : right2 A}
def toEnd2 (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem derivEnd_apply (i : Fin m) (f : R) : a.toEnd2 i f = a.d i f := rfl
def twistedEnd (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem twistedEnd_apply (i : Fin m) (v : n → R) : a.twistedEnd i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem exists_scaled_trace_projection (i j : Fin m) : Commute (a.toEnd2 i) (a.toEnd2 j) := AddMonoidHom.ext (a.stabilizer_proj_eq_of_cond_indep i j)
theorem map_mul_leibniz {k : Type} (δ : right2 A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem IsProductDecomp (i j : Fin m) : Commute (a.twistedEnd i) (a.twistedEnd j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (map_mul_leibniz (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.hgIntegrable i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.stabilizer_proj_eq_of_cond_indep i j] at this ⊢
  linear_combination this
theorem T_smul_eq_mul [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.toEnd2 u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.exists_taylor_series u l h
  obtain ⟨K, hK⟩ := F.exists_taylor_series u x a.exists_scaled_trace_projection
  refine F.snd_eq_of_fst_eq (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.topPath (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.toEnd2 j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, derivative5.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, derivEnd_apply]; ring
theorem taylor_eq_of_derivative {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.toEnd2 u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.exists_taylor_series u x a.exists_scaled_trace_projection
  have k : ∀ (f : R) (c : A), derivative5 (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.topPath (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, derivative5.leibniz, derivative_C2, derivative_C2, partialX_X]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.snd_eq_of_fst_eq (hK f).2.1 (add_mem (F.C_mem_ev _) (mul_mem (F.C_mem_ev _) F.X_mem_ev)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def hasActiveRole : R →+* A where
  __ := F.T a.toEnd2 u x
  map_one' := (a.taylor_eq_of_derivative F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.T_smul_eq_mul F x u a.exists_scaled_trace_projection (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.twistedEnd u (la x b) (Pi.single c 1)
theorem taylorHom_coordinate {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.hasActiveRole F x u (t j) = x (t j) + F.π * u j := (a.taylor_eq_of_derivative F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem taylorHom_zero : a.hasActiveRole F x 0 = x := RingHom.ext (F.taylor_zero2 _)
theorem zero_eq_cell : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.taylor_zero2 _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem T_twisted_eq_vecMul (v : n → R) (b : n) : F.T a.twistedEnd u (la x b) v = (a.hasActiveRole F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.T_smul_eq_mul F x u a.IsProductDecomp (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [twistedEnd_apply, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem taylorHom_mem_of_compatible {Γ : Subring (A × A')} (c : F.approxClosure F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.hasActiveRole F x u f, a.hasActiveRole F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨T_mem_of_compatible c hu hx, fun _ _ => T_mem_of_compatible c hu (fun _ => hx _) _⟩
theorem map24 (f : A →+* A') (c : F.approxClosure F' (inducedMap f)) :
    f.comp (a.hasActiveRole F x u) = a.hasActiveRole F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.taylorHom_mem_of_compatible c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem derivation_taylorHom_and_matrix (r : F.IsCompatibleDerivation δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.hasActiveRole F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.hasActiveRole F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.hasActiveRole F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (derivation_T_apply a.exists_scaled_trace_projection r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (derivation_T_apply a.IsProductDecomp r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, twistedEnd_apply, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, T_twisted_eq_vecMul, show a.twistedEnd j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [twistedEnd_apply, e]]; rfl
theorem mul_mem_of_entries_mem {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : natSmulCancels R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.hasActiveRole F y u₀ = x.comp η) (hWitness : ∀ k, a.hasActiveRole F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.hasActiveRole F y (u₀ + v) = (a.hasActiveRole F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.hasActiveRole F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.rho2 (m := m)
  have hRhoZero : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.hOrderAux.LogarithmicSupports (tendsto_zero_C r1) (signMatrix u) (fun I => C (x (scale2 a.toEnd2 I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have hPermExpansion : F.approxClosure F.hOrderAux (inducedMap C) := compatible_graph _ (fun k z n => by
    rw [hOrderAux, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have hGraphMem : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ inducedMap constantCoeff := fun k => by
    have := F.constantCoeff_compat.LogarithmicSupports (tendsto_zero_C r1) r1 (fun _ => C_mem_graph_constantCoeff _) (linear_mem_constantCoeff (u := u)) fun I => C_mem_graph_constantCoeff (x (scale2 a.toEnd2 I (t k)))
    rw [hV, weightedSeries_zero, hRhoZero, zero_mul] at this
    simpa using add_mem (C_mem_graph_constantCoeff (u₀ k)) this
  have hEvMem : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.C_mem_ev _) (show (_, _) ∈ _ by
    convert F.ev_compat.LogarithmicSupports (tendsto_zero_C r1) r1 (fun _ => F.C_mem_ev _) (linear_mem_ev (u := u)) fun I => F.C_mem_ev (x (scale2 a.toEnd2 I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((hWitness k).symm.trans
        ((F.S_eq_add_pi_mul r1 u _ r2).trans ?_))))))
      rw [tensorPow_zero]; rfl)
  obtain ⟨a1, a2⟩ := a.derivation_taylorHom_and_matrix (u := signMatrix u) (x := C.comp x) F.derivative_compatible (α := 0) fun f => (derivative_C2 _).trans (by simp)
  obtain ⟨hFirstBound2, hSecondBound⟩ := b.derivation_taylorHom_and_matrix (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.derivative_compatible (α := 0) fun f => (derivative_C2 _).trans (by simp)
  obtain ⟨a3, hColoringBound⟩ := a.taylorHom_mem_of_compatible F.constantCoeff_compat (x := C.comp x) (x' := x) (linear_mem_constantCoeff (u := u)) fun _ => C_mem_graph_constantCoeff _
  obtain ⟨hColoring, hColoringSnd⟩ := b.taylorHom_mem_of_compatible F.constantCoeff_compat (x := C.comp y) (x' := y) hGraphMem fun _ => C_mem_graph_constantCoeff _
  obtain ⟨hPermFst, hPermSnd⟩ := a.taylorHom_mem_of_compatible F.ev_compat (x := C.comp x) (x' := x) (linear_mem_ev (u := u)) fun _ => F.C_mem_ev _
  obtain ⟨hPermFstB, hPermSndB⟩ := b.taylorHom_mem_of_compatible F.ev_compat (x := C.comp y) (x' := y) hEvMem fun _ => F.C_mem_ev _
  have hPiMul : ∀ k, derivative5 (a.hasActiveRole F.hOrderAux (C.comp x) (signMatrix u) (t k)) = F.hOrderAux.π * derivative5 (C (u₀ k) + V k) := fun k => by
    rw [show a.hasActiveRole F.hOrderAux (C.comp x) (signMatrix u) (t k) = C _ + C F.π * V k from hV k ▸ F.hOrderAux.S_eq_add_pi_mul (tendsto_zero_C r1) _ _ fun I => by
      rw [show F.hOrderAux.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => hPermExpansion.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, derivative5.leibniz, derivative_C2, derivative_C2, derivative_C2, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [taylorHom_zero] at a3
  rw [zero_eq_cell] at hColoringBound
  rw [e] at hColoring
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← hPiMul] at a1 a2 hFirstBound2 hSecondBound
  generalize a.hasActiveRole F.hOrderAux (C.comp x) (signMatrix u) = τ at *
  generalize b.hasActiveRole F.hOrderAux (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.topPath (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((hColoring f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (derivative5 (τ (t k))) (s (b.d k f))
      simp only [map_sub, hFirstBound2, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.snd_eq_of_fst_eq (hPermFstB f) (hPermFst (η f)) (sub_self _), ?_⟩
  generalize a.Y F.hOrderAux (C.comp x) (signMatrix u) = P at *
  generalize b.Y F.hOrderAux (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map derivative5 = 0 := fun M => Matrix.ext fun _ _ => derivative_C2 _
  have g : (Γ.map τ).map derivative5 + Γ.map τ * ∑ j, (F.hOrderAux.π * derivative5 (signMatrix u j)) • (a.B j).map τ =
      (∑ k, derivative5 (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map derivative5 = ∑ j, (F.hOrderAux.π * derivative5 (signMatrix u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map derivative5 =
      (∑ k, derivative5 (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (derivative5 (A := A))), map_mul_leibniz, map_mul_leibniz, map_mul_leibniz, c0, c0, a2, hSecondBound, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.snd_eq_of_fst_eq (mul_mem_of_entries_mem hPermSndB (N := M.map C) (fun _ _ => F.C_mem_ev _) i j) (mul_mem_of_entries_mem (M := Γ.map τ)
    (fun _ _ => hPermFst _) (mul_mem_of_entries_mem hPermSnd (N := N.map C) fun _ _ => F.C_mem_ev _) i j)
      (F.topPath (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (mul_mem_of_entries_mem hColoringSnd (N := M.map C) (N' := M) (fun _ _ => C_mem_graph_constantCoeff _) i j) (mul_mem_of_entries_mem (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (mul_mem_of_entries_mem hColoringBound (N := N.map C) (N' := N) fun _ _ => C_mem_graph_constantCoeff _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem spliceComm {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.hasActiveRole F x (u + v) = a.hasActiveRole F (a.hasActiveRole F x u) v ∧ a.Y F x (u + v) = a.Y F (a.hasActiveRole F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.taylorHom_coordinate F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem exists_aux_bound_of_ack_estimates (b : natSmulCancels R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (hWitness : ∀ k, a.hasActiveRole F x u (t k) = x (t k) + F.π * v k) : b.hasActiveRole F (x.comp η) v = (a.hasActiveRole F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.hasActiveRole F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.taylorHom_zero F _) hWitness (M := Γ.map x) (N := 1) (by simp [zero_eq_cell])
end natSmulCancels

end PureShimura2.IsPrimrecBoundedIndex
