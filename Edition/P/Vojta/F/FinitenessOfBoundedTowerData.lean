/- Reading edition
Proves finiteness of bounded tower data by encoding each datum using a frame, a top index,
a Boolean, an integer tuple, and two natural numbers.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

namespace ArithmeticCore.V.AuxiliaryTower

theorem bounded_tower_data_finite : boundedTowerDataFiniteStatement := by
  intro Φ B _ _ s l c W A
  let g : FrameExponentData Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine Set.Finite.subset (Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_univ.prod
    ((Set.Finite.pi' fun _ : Fin s => Set.finite_Icc (-(A : ℤ)) A).prod
      ((Set.finite_Iic 1).prod (Set.finite_Iic W)))))) ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, fun i => ?_, ?_, ?_⟩
  · have h : |κ.e i| ≤ A := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast he i
    exact abs_le.mp h
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end ArithmeticCore.V.AuxiliaryTower
