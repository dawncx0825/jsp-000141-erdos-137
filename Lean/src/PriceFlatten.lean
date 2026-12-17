import PricePanel
import PriceCableCut
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset Setting
open scoped Classical
noncomputable section
variable {E X I : Type} [Field E] [Fintype I] {S C : I → Type}
    {T D : ∀ i, ℕ → Request (S i) (C i) X} {m : I → ℕ} {w k N : ℕ}
    (L : ∀ i, ∀ a : Fin (m i), Lane E (T i a) (D i a) w k)
    (F : ∀ i, (Fin (m i) → E) →ₗ[E] (Space E N × (Fin (m i) → E)))
    (R : Space E N ≃ₗ[E] Space E N)

abbrev Channels (m : I → ℕ) := Σ i, Fin (m i)

def gather (m : I → ℕ) (k : ℕ) : (Channels m × Fin (6*k+3)) ≃ Whole m k where
  toFun p := ⟨p.1.1,p.1.2,p.2⟩
  invFun p := (⟨p.1,p.2.1⟩,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def middleMat : Matrix (Channels m) (Fin (2*N+1) ⊕ Channels m) E :=
  of fun p =>
    let y := F p.1 (Pi.single p.2 1)
    Sum.elim (R y.1) (fun q => if e : q.1 = p.1 then y.2 (e ▸ q.2) else 0)

def lanes (p : Channels m) := L p.1 p.2

variable [LinearOrder (Channels m)]

set_option maxHeartbeats 1000000 in
theorem flattened (p : Channels m × Fin (6*k+3)) (z : Fin (2*N+1) ⊕ Channels m × Fin (6*k+3)) :
    obsMatrix (fun i => panelMap (L i) (F i)) R (gather m k p)
        (Sum.map id (gather m k) z) = cable (lanes L) (middleMat F R) p z := by
  rcases p with ⟨⟨i,a⟩,u⟩
  rcases z with b | ⟨⟨j,b⟩,v⟩
  · change R (basisRow (fun i => panelMap (L i) (F i)) ⟨i,a,u⟩ ∘ Sum.inl) b = _
    rw [main_atom,primary_coordinate];rfl
  · change (panelMap (L j) (F j) (pick (A:=fun i => Panel (m i) k) j (atom i (a,u)))).2 (b,v) = _
    by_cases h : j = i
    · subst j
      rw [own_atom,aux_coordinate]
      simp [cable,lanes,middleMat]
    · have he : (⟨i,a⟩ : Channels m) ≠ ⟨j,b⟩ := fun e => h (congrArg Sigma.fst e.symm)
      rw [other_atom _ h,map_zero]
      simp only [cable,of_apply,Sum.elim_inr,he,ite_false,middleMat,dite_eq_right h,mul_zero]
      change (0:E) = (L j b).receive 0 v
      rw [map_zero];rfl
end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.flattened
