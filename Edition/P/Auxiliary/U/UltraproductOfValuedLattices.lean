/- Reading edition
Quotients a product of complete valued lattices by vanishing distance along an
ultrafilter into a bounded lattice. When total mass is eventually bounded, the
ultralimit valuation is modular, strictly monotone, and complete via diagonal cutoffs.
-/

module

public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness
public import P.Auxiliary.U.UltrafilterLimitsAndDiagonalSelection

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.UltraproductLattice
open ValuedLattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]

def DistTendstoZero (a b : ∀ i, L i) : Prop := Tendsto (fun i => dist2 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem DistTendstoZero.of_le2 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, dist2 (a i) (b i) ≤ f i) :
    DistTendstoZero 𝒰 L a b := squeeze_zero (fun _ => valDist_nonneg ..) h hf

theorem DistTendstoZero.of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : DistTendstoZero 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, valDist_self])

theorem DistTendstoZero.symm {a b : ∀ i, L i} (h : DistTendstoZero 𝒰 L a b) : DistTendstoZero 𝒰 L b a :=
    .of_le2 h fun _ => (valDist_comm ..).le

theorem DistTendstoZero.trans {a b c : ∀ i, L i} (h : DistTendstoZero 𝒰 L a b) (h' : DistTendstoZero 𝒰 L b c) :
    DistTendstoZero 𝒰 L a c :=
  .of_le2 (by simpa using Tendsto.add h h') fun i => valDist_triangle _ (b i) _

theorem DistTendstoZero.sup2 {a a' b b' : ∀ i, L i} (h : DistTendstoZero 𝒰 L a a') (h' : DistTendstoZero 𝒰 L b b') :
    DistTendstoZero 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : DistTendstoZero 𝒰 L (a ⊔ b) (a' ⊔ b) := .of_le2 h fun _ => valDist_sup_le ..
  have h₂ : DistTendstoZero 𝒰 L (b ⊔ a') (b' ⊔ a') := .of_le2 h' fun _ => valDist_sup_le ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem DistTendstoZero.inf2 {a a' b b' : ∀ i, L i} (h : DistTendstoZero 𝒰 L a a') (h' : DistTendstoZero 𝒰 L b b') :
    DistTendstoZero 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : DistTendstoZero 𝒰 L (a ⊓ b) (a' ⊓ b) := .of_le2 h fun _ => valDist_inf_le ..
  have h₂ : DistTendstoZero 𝒰 L (b ⊓ a') (b' ⊓ a') := .of_le2 h' fun _ => valDist_inf_le ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def approxSetoid : Setoid (∀ i, L i) := ⟨DistTendstoZero 𝒰 L, fun _ => .of_eventually_eq (.of_forall fun _ => rfl), .symm, .trans⟩

def Ultraproduct : Type u := Quotient (approxSetoid 𝒰 L)

variable {L}

def Ultraproduct.mk (a : ∀ i, L i) : Ultraproduct 𝒰 L := Quotient.mk (approxSetoid 𝒰 L) a

variable {𝒰}

theorem Ultraproduct.mk_surjective3 : Function.Surjective (Ultraproduct.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem Ultraproduct.mk_eq_mk_iff2 {a b : ∀ i, L i} : Ultraproduct.mk 𝒰 a = Ultraproduct.mk 𝒰 b ↔ DistTendstoZero 𝒰 L a b := Quotient.eq

instance : Max (Ultraproduct 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => DistTendstoZero.sup2 h h'⟩
instance : Min (Ultraproduct 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => DistTendstoZero.inf2 h h'⟩

theorem Ultraproduct.mk_sup (a b : ∀ i, L i) : Ultraproduct.mk 𝒰 (a ⊔ b) = Ultraproduct.mk 𝒰 a ⊔ Ultraproduct.mk 𝒰 b := rfl
theorem Ultraproduct.mk_inf (a b : ∀ i, L i) : Ultraproduct.mk 𝒰 (a ⊓ b) = Ultraproduct.mk 𝒰 a ⊓ Ultraproduct.mk 𝒰 b := rfl

instance : Lattice (Ultraproduct 𝒰 L) :=
  Lattice.mk'
    (Ultraproduct.mk_surjective3.forall₂.2 fun a b => congrArg (Ultraproduct.mk 𝒰) (sup_comm a b))
    (Ultraproduct.mk_surjective3.forall₃.2 fun a b c => congrArg (Ultraproduct.mk 𝒰) (sup_assoc a b c))
    (Ultraproduct.mk_surjective3.forall₂.2 fun a b => congrArg (Ultraproduct.mk 𝒰) (inf_comm a b))
    (Ultraproduct.mk_surjective3.forall₃.2 fun a b c => congrArg (Ultraproduct.mk 𝒰) (inf_assoc a b c))
    (Ultraproduct.mk_surjective3.forall₂.2 fun _ _ => congrArg (Ultraproduct.mk 𝒰) sup_inf_self)
    (Ultraproduct.mk_surjective3.forall₂.2 fun _ _ => congrArg (Ultraproduct.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def Ultraproduct.mkLatticeHom : LatticeHom (∀ i, L i) (Ultraproduct 𝒰 L) := ⟨⟨Ultraproduct.mk 𝒰,
    Ultraproduct.mk_sup⟩, Ultraproduct.mk_inf⟩

theorem Ultraproduct.mk_monotone : Monotone (Ultraproduct.mk 𝒰 (L := L)) := OrderHomClass.mono (Ultraproduct.mkLatticeHom 𝒰 L)

theorem Ultraproduct.mk_le_mk_of_eventually {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    Ultraproduct.mk 𝒰 a ≤ Ultraproduct.mk 𝒰 b :=
  sup_eq_right.1 (Ultraproduct.mk_eq_mk_iff2.2 (.of_eventually_eq (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (Ultraproduct 𝒰 L) where
  top := Ultraproduct.mk 𝒰 ⊤
  le_top := Ultraproduct.mk_surjective3.forall.2 fun _ => Ultraproduct.mk_monotone le_top
  bot := Ultraproduct.mk 𝒰 ⊥
  bot_le := Ultraproduct.mk_surjective3.forall.2 fun _ => Ultraproduct.mk_monotone bot_le

theorem exists_eventual_upper_bound_with_val {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := exists_enat_cutoff 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteValuedLattice.isLUB_val_iSup mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (val_mono (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem exists_eventual_lower_bound_with_val {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := exists_enat_cutoff 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteValuedLattice.isGLB_val_iInf anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (val_mono (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem Ultraproduct.exists_monotone_lift {A : ℕ → Ultraproduct 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, Ultraproduct.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => Ultraproduct.mk_surjective3 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, Ultraproduct.mk_sup, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem Ultraproduct.exists_antitone_lift {A : ℕ → Ultraproduct 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, Ultraproduct.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => Ultraproduct.mk_surjective3 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [Ultraproduct.mk_inf, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), mass2 (L i) ≤ C)
include hC

theorem tendsto_val_ultrafilterLimit (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultrafilterLimit 𝒰 fun i =>
    val (a i))) :=
  tendsto_ultrafilterLimit_of_bounded 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CompleteValuedLattice.val_nonneg _)).trans_le
      ((CompleteValuedLattice.val_le_total _).trans hi))

theorem DistTendstoZero.ultrafilterLimit_val_eq {a b : ∀ i, L i} (h : DistTendstoZero 𝒰 L a b) :
    (ultrafilterLimit 𝒰 fun i => val (a i)) = ultrafilterLimit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_val_ultrafilterLimit hC a).sub (tendsto_val_ultrafilterLimit hC b)).abs h fun _ => abs_val_sub_le_valDist ..

def Ultraproduct.val : Ultraproduct 𝒰 L → ℝ := Quotient.lift (fun a => ultrafilterLimit 𝒰 fun i =>
    AuxiliaryTheory.val (a i)) fun _ _ h => DistTendstoZero.ultrafilterLimit_val_eq hC h

theorem Ultraproduct.tendsto_val_mk (a : ∀ i, L i) : Tendsto (fun i =>
    AuxiliaryTheory.val (a i)) 𝒰 (𝓝 (Ultraproduct.val hC (Ultraproduct.mk 𝒰 a))) :=
  tendsto_val_ultrafilterLimit hC a

theorem Ultraproduct.val_sup_add_val_inf2 (A B : Ultraproduct 𝒰 L) : Ultraproduct.val hC (A ⊔ B) +
    Ultraproduct.val hC (A ⊓ B) = Ultraproduct.val hC A + Ultraproduct.val hC B := by
  obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective3 A
  obtain ⟨b, rfl⟩ := Ultraproduct.mk_surjective3 B
  exact tendsto_nhds_unique ((Ultraproduct.tendsto_val_mk hC (a ⊔ b)).add
      (Ultraproduct.tendsto_val_mk hC (a ⊓ b)))
    (((Ultraproduct.tendsto_val_mk hC a).add (Ultraproduct.tendsto_val_mk
        hC b)).congr fun i => (ValuedLattice.val_sup_add_val_inf2 (a i) (b i)).symm)

theorem Ultraproduct.strict : StrictMono (Ultraproduct.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective3 A
  obtain ⟨b, rfl⟩ := Ultraproduct.mk_surjective3 B
  have hb : Ultraproduct.mk 𝒰 (a ⊔ b) = Ultraproduct.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => dist2 (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (Ultraproduct.val hC (Ultraproduct.mk 𝒰 (a ⊔ b)) -
      Ultraproduct.val hC (Ultraproduct.mk 𝒰 a))) :=
    ((Ultraproduct.tendsto_val_mk hC (a ⊔ b)).sub (Ultraproduct.tendsto_val_mk
        hC a)).congr fun i => (valDist_of_le le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => valDist_nonneg ..).lt_of_ne fun h => hAB.ne (Ultraproduct.mk_eq_mk_iff2.2 ?_))
  rwa [← h] at hd

theorem Ultraproduct.up (A : ℕ → Ultraproduct 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => Ultraproduct.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => Ultraproduct.val hC (A n)) atTop (𝓝 (Ultraproduct.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := Ultraproduct.exists_monotone_lift hA
  obtain rfl : A = fun n => Ultraproduct.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hValLe⟩ := exists_eventual_upper_bound_with_val ha (fun n =>
      Ultraproduct.tendsto_val_mk hC (a n)) (le_ciSup hb)
  have hle : ∀ n, Ultraproduct.mk 𝒰 (a n) ≤ Ultraproduct.mk 𝒰 b := fun n => Ultraproduct.mk_le_mk_of_eventually (hab n)
  refine ⟨Ultraproduct.mk 𝒰 b, hle, ?_⟩
  suffices h : Ultraproduct.val hC (Ultraproduct.mk 𝒰 b) = ⨆ n, Ultraproduct.val hC (Ultraproduct.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((Ultraproduct.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (Ultraproduct.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (Ultraproduct.tendsto_val_mk hC b) (hValLe k)).trans (add_le_add_right hk.le _)

theorem Ultraproduct.exists_antitone_limit (A : ℕ → Ultraproduct 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n =>
    Ultraproduct.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => Ultraproduct.val hC (A n)) atTop (𝓝 (Ultraproduct.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := Ultraproduct.exists_antitone_lift hA
  obtain rfl : A = fun n => Ultraproduct.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hValGe⟩ := exists_eventual_lower_bound_with_val ha (fun n =>
      Ultraproduct.tendsto_val_mk hC (a n)) (ciInf_le hb)
  have hle : ∀ n, Ultraproduct.mk 𝒰 b ≤ Ultraproduct.mk 𝒰 (a n) := fun n => Ultraproduct.mk_le_mk_of_eventually (hab n)
  refine ⟨Ultraproduct.mk 𝒰 b, hle, ?_⟩
  suffices h : Ultraproduct.val hC (Ultraproduct.mk 𝒰 b) = ⨅ n, Ultraproduct.val hC (Ultraproduct.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((Ultraproduct.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (Ultraproduct.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (Ultraproduct.tendsto_val_mk hC b) (hValGe k))

@[reducible] def Ultraproduct.valuedLattice : ValuedLattice (Ultraproduct 𝒰 L) where
  val := Ultraproduct.val hC
  val_sup_add_val_inf2 := Ultraproduct.val_sup_add_val_inf2 hC
  strict := Ultraproduct.strict hC
  up := Ultraproduct.up hC
  down := Ultraproduct.exists_antitone_limit hC

theorem Ultraproduct.val_bot4 : Ultraproduct.val hC ⊥ = 0 :=
  ultrafilterLimit_eq_of_tendsto (tendsto_const_nhds.congr fun _ => CompleteValuedLattice.val_bot.symm)

@[reducible] def Ultraproduct.completeValuedLattice : CompleteValuedLattice (Ultraproduct 𝒰 L) :=
    @CompleteValuedLattice.toCompleteValued _ _ _ (Ultraproduct.valuedLattice hC) (Ultraproduct.val_bot4 hC)

end AuxiliaryTheory.UltraproductLattice
