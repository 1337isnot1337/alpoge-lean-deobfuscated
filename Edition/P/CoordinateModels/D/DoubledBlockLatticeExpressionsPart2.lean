/- Reading edition
Defines a doubling operation on submodules via even and odd reindexing and proves it
preserves lattice expressions with halved or parity weights.
-/

module

public import P.CoordinateModels.L.LevelCompatibleLatticeReindexingPart2
public import P.CoordinateModels.T.TorusConjugatedTransvectionsPart3

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

def doubleBlock (G : Condition p m) : Condition p m :=
  G.map (reindex2 p m (2 * · + 1) - reindex2 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • reindex2 p m (2 * ·))

theorem double_block_sup (G G' : Condition p m) : doubleBlock (G ⊔ G') = doubleBlock G ⊔ doubleBlock G' := by
  simp only [doubleBlock, Submodule.map_sup, sup_sup_sup_comm]

private theorem reindex_mem_of_range {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : LevelVector p m) :
    reindex2 p m r y ∈ supportedOn p m S :=
  mem_supportedOn_iff.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def doublingHom (y : LevelVector p m) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  (Finsupp.lapply 0).smulRight (reindex2 p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (reindex2 p m (2 * ·) y)

theorem doubling_hom_apply (y v : LevelVector p m) :
    doublingHom y v = v 0 • reindex2 p m (2 * · + 1) y + v 1 • reindex2 p m (2 * ·) y := rfl

theorem map_doubling_hom_eq_double_line (y : LevelVector p m) : (twistedBlock 0 0 1 (-1)).map (doublingHom y) = doubleBlock (toFamily2 y) := by
  simp only [twistedBlock, doubleBlock, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [doubling_hom_apply, Finsupp.single_apply, sub_eq_add_neg]

theorem doubling_hom_respects_parity (y : LevelVector p m) :
    respectsWeights (doublingHom y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [doubling_hom_apply, Finsupp.single_apply] <;>
    exact reindex_mem_of_range (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

namespace TorusOrbits.LatticeExpr

theorem double_block_parity {G : Condition p m} (hG : G.FG) : X.LatticeExpr (fun l => (l % 2 : ℕ)) (doubleBlock G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (LatticeExpr.of_base (B := twistedBlock 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.graded_of_isUnit (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (doubling_hom_respects_parity y)
    rwa [map_doubling_hom_eq_double_line] at this
  | sup _ _ _ _ h h' => rw [double_block_sup]; exact h.sup2 h'

theorem double_block_lift_weight {w : ℕ → ℤ} {G : Condition p m} (h : X.LatticeExpr w G) :
    X.LatticeExpr (fun l => w (l / 2)) (doubleBlock G) := by
  unfold doubleBlock
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → respectsWeights (reindex2 p m r) w fun l => w (l / 2) :=
    fun r hr => respectsWeights_reindex fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).sub2 (g _ fun _ => by omega))).sup2
    (h.map ((g _ fun _ => by omega).smul _))

theorem exists_power_series_correction {G : Condition p m} (h : X.LatticeExpr Nat.cast G) :
    X.LatticeExpr Nat.cast
      (G.map (reindex2 p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((double_block_parity (X := X) h.1).add (double_block_lift_weight h)).map
    (respectsWeights_reindex (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : reindex2 p m (fun l => l / 2 + l % 2) ∘ₗ reindex2 p m (2 * ·) = LinearMap.id :=
    reindex_comp_of_leftInverse fun l => by omega
  have e' : reindex2 p m (fun l => l / 2 + l % 2) ∘ₗ reindex2 p m (2 * · + 1) = reindex2 p m (· + 1) := by
    rw [reindex_comp]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [doubleBlock, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end TorusOrbits.LatticeExpr
end AuxiliaryTheory.CoordinateModels
