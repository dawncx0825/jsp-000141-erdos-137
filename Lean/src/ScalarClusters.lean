import ScalarCluster

/- The common high-rank quotient, allowing different numbers of
automorphisms in different clusters. -/
namespace Erdos137.Scalar.Sink
open Module Submodule Setting Erdos137.Relative
open scoped Classical
noncomputable section

structure Family (G K M : Type) [Field K] (X : ℕ) where
  J : M → Type
  [finite : ∀ m, Fintype (J m)]
  U : M → Type
  slice : ∀ m, Slice G (J m) (U m) X
  labels : (Σ m, J m) ≃ G × Bool
  agree : ∀ m j, labels ⟨m,j⟩ = (slice m).label j
  A : ∀ m, J m → Matrix (Fin 2) (Fin 2) K
  det : ∀ m j, (A m j).det ≠ 0

attribute [instance] Family.finite

namespace Family
variable {G K M : Type} [Field K] {X : ℕ} (F : Family G K M X)

abbrev Slot := Σ m, F.J m × Cell X

def slots : F.Slot ≃ BandSlot G X where
  toFun x := (F.slice x.1).slot x.2
  invFun s := let j := F.labels.symm (s.1,s.2.1)
              ⟨j.1,j.2,s.2.2⟩
  left_inv := by
    rintro ⟨m,j,c⟩
    have hh : F.labels.symm ((F.slice m).label j) = ⟨m,j⟩ := by
      rw [← F.agree,F.labels.symm_apply_apply]
    exact congrArg (fun x : Σ m, F.J m => (⟨x.1,x.2,c⟩ : F.Slot)) hh
  right_inv := by
    rintro ⟨g,b,c⟩
    simp only [Slice.slot,← F.agree,Sigma.eta,F.labels.apply_symm_apply]

def unit (r w : ℕ) (m : M) :=
  ((F.slice m).envelope (F.A m) (F.det m)).complete r w

variable [Fintype M] [Nonempty M] (r w : ℕ)

def assembled := Component.combined (Component.pad (F.unit r w))

theorem dim : finrank K (F.assembled r w).U =
    ∑ m, (1+r*(2*Fintype.card (F.J m)))*(2*(r*w)+1) := by
  rw [assembled,Component.dimension]
  exact Finset.sum_congr rfl fun m _ =>
    ((F.slice m).envelope (F.A m) (F.det m)).complete_degree r w

theorem levels (m : M) (s : F.J m × Cell X) (l : ℕ) :
    (F.assembled r w).output (⟨m,s⟩,l) =
      ((F.slice m).setting (F.A m) (F.det m)).levels (r*w) (r*w) (r*w) (s,l) := by
  have hz : (F.unit r w m).output (s,0) = ⊤ := by
    rw [unit,Envelope.complete_output]
    exact row_top _ (F.det m _) _ _ (fun _ => Nat.zero_le _)
  exact (Component.join_at (F.unit r w) m s l hz).trans
    (congrFun (((F.slice m).envelope (F.A m) (F.det m)).complete_output r w) _)

theorem target (s : BandSlot G X) (A : Matrix (Fin 2) (Fin 2) K)
    (ha : A.det ≠ 0) (u : K)
    (hu : ∀ j, A 0 j = u * F.A (F.slots.symm s).1 (F.slots.symm s).2.1 0 j) :
    let N := r*w
    ∃ q : Fin (2*N+1) → ℕ,
      Adapted (fun l => (F.assembled r w).output (F.slots.symm s,l)) q (rho (2*N) A) ∧
      ∀ i, (q i:ℝ) = order (2*N) (bandTrace s) (bandOrder s) i.val := by
  obtain ⟨⟨m,z⟩,rfl⟩ := F.slots.surjective s
  intro N
  rw [F.slots.symm_apply_apply] at hu ⊢
  simp_rw [F.levels]
  change ∃ q : Fin (2*N+1) → ℕ, _ ∧ ∀ i, (q i:ℝ) =
    order (2*N) (bandTrace ((F.slice m).slot z)) (bandOrder ((F.slice m).slot z)) i.val
  have he := (F.slice m).cast_orders (F.A m) (F.det m) z
  rw [← he.1,← he.2]
  exact ⟨_,((F.slice m).setting (F.A m) (F.det m)).leading N z A ha u hu⟩
end Family
end
end Erdos137.Scalar.Sink
