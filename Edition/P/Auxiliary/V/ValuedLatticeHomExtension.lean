/- Reading edition
Equips the order dual of a valued lattice with negated values and constructs
value-preserving lattice homomorphisms from dense compatible relations, plus a dimension
formula for preimages under matrices.
-/

module

public import P.Auxiliary.R.RelativeSizeCalculusDimension
public import P.Auxiliary.V.ValuedLatticeMapExtension

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open ValuedLattice SubmoduleModel FiniteRankModel
open OrderDual (ofDual toDual)
universe u

@[reducible] private def orderDualValuedLattice (L : Type*) [Lattice L] [ValuedLattice L] : ValuedLattice Lᵒᵈ where
  val a := -val (ofDual a)
  val_sup_add_val_inf2 a b := by
    rw [← neg_add, ← neg_add, ← ValuedLattice.val_sup_add_val_inf2 (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (ValuedLattice.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := ValuedLattice.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := ValuedLattice.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L'] {P : L → L' → Prop}

theorem exists_dist_le_for_related_points (iso : ∀ {a a' b b'}, P a a' → P b b' → dist2 a' b' = dist2 a b)
    (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → dist2 c x' ≤ dist2 a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => dist2 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := ValuedLattice.exists_limit_of_cauchy b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [ValuedLattice.valDist_triangle (b m) a (b n), ValuedLattice.valDist_comm (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => dist2 (b' n) c + dist2 a (b n) + dist2 a x)
    (by simpa using (hc.add hda).add_const (dist2 a x)) fun n => ?_⟩
  linarith [ValuedLattice.valDist_triangle c (b' n) x', ValuedLattice.valDist_triangle (b n) a x, ValuedLattice.valDist_comm c (b' n),
    ValuedLattice.valDist_comm (b n) a, iso (hP n) hx]

theorem exists_lattice_hom_of_dense_relation (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := orderDualValuedLattice L
  let _ := orderDualValuedLattice L'
  obtain ⟨f, hfP, hfv, hfAux⟩ := ValuedLattice.reduction_baseChange (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => hfAux (toDual a) (toDual b)⟩
  have hWitness : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => ValuedLattice.eq_of_le_of_val_le
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), hWitness⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [ValuedLattice.val_sup_add_val_inf2 (g a) (g b), ValuedLattice.val_sup_add_val_inf2 a b, hWitness a, hWitness b, hWitness (a ⊔ b), hWitness (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : FiniteRankModel.{u} R}

theorem dim_comap_of_card_succ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    size2 (B.comap2 t : N.Sub ι) =
      size2 (⊤ : N.Sub ι) + size2 B - size2 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := FiniteRankModel.dim_eq_map_add_ker t (B.comap2 t : N.Sub ι)
  have h2 := FiniteRankModel.dim_eq_map_add_ker t (⊤ : N.Sub ι)
  rw [SubmoduleModel.Sub.map_comap_eq2, inf_of_le_right (SubmoduleModel.Sub.comap_mono2 t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [FiniteRankModel.dim_sup_add_dim_inf ((⊤ : N.Sub ι).map t) B]

theorem exists_dim_preserving_hom_of_dense {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (mass_eq : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → size2 A' = size2 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ valClosure {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toSubmoduleModel.Hom N'.toSubmoduleModel, PreservesDim χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, hWitness⟩ := exists_lattice_hom_of_dense_relation (P := P ι) (fun h => by simpa [val_eq_dim] using mass_eq h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), CompleteValuedLattice.eq_bot_of_val_nonpos ((hWitness ⊥).trans ((val_eq_dim _).trans FiniteRankModel.dim_bot)).le⟩,
      hP, hWitness⟩
  choose F hP hWitness using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, size2 (F ι A) = size2 A := fun ι _ A => by
    simpa [val_eq_dim] using hWitness ι A
  have hMatrixSub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => ValuedLattice.eq_of_agree_on_dense (dense _)
    (fun A B => (ValuedLattice.valDist_map_le (OrderHomClass.mono _) (hWitness _) _ _).trans (FiniteRankModel.dist_map_le2 t A B))
    (fun A B => (FiniteRankModel.dist_map_le2 t _ _).trans (ValuedLattice.valDist_map_le (OrderHomClass.mono _) (hWitness _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.comap2 t) = (F κ B).comap2 t := fun t B => by
    refine FiniteRankModel.eq_of_le_of_dim_le ((SubmoduleModel.Sub.le_comap_map2 t _).trans ?_) (le_of_eq ?_)
    · rw [← hMatrixSub]; exact SubmoduleModel.Sub.comap_mono2 t (OrderHomClass.mono _ (SubmoduleModel.Sub.map_comap_le2 t B))
    · rw [hlg, dim_comap_of_card_succ, dim_comap_of_card_succ, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, hMatrixSub,
      TopHomClass.map_top]
  exact ⟨⟨F, hMatrixSub, hcomap⟩, hlg, hP⟩

end AuxiliaryTheory.ScalarExtension
