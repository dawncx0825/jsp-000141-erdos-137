import UpJetMarkTiles
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up Real
open scoped Classical BigOperators
noncomputable section
variable {K ι Q P : Type} [Field K] [NumberField K]
  {S : ι → Sector} {t : ℝ} {n G : ℕ} {p : Q → P → Fin n → ι}

def Tape.hasMark (u : Tape K ι S t) (j : ι) (g : Gal(K/ℚ)) (D : Band) :=
  ∃ i, u.key i = j ∧ u.act i = g ∧ u.bands i = D ∧ u.top i = t

variable [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))
  {j : ι} {g : Gal(K/ℚ)} {D : Band}

theorem Tape.keep (h : u.hasMark j g D) : (play u ds).hasMark j g D := by
  induction ds generalizing u with
  | nil => exact h
  | cons a ds ih =>
    obtain ⟨i,h⟩ := h
    exact ih (append u a) ⟨.inl i,h⟩

theorem Tape.fresh (a : Pass K ι p t) (ha : a ∈ ds) (h : a.offers j g D) :
    (play u ds).hasMark j g D := by
  induction ds generalizing u with
  | nil => simp at ha
  | cons d ds ih =>
    rcases List.mem_cons.mp ha with rfl|hm
    · obtain ⟨i,hg,k,hk⟩ := h
      exact Tape.keep (append u a) ds ⟨.inr ⟨j,i,k⟩,rfl,hg,hk,rfl⟩
    exact ih (append u d) hm

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Up Erdos137.Scalar.Frame Erdos137.Price Real
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {top : ℝ}

variable {α : Type*} (f : Fin G → σ → List α)
theorem in_run (a : History G σ) (r : Fin G) (z : σ) (ha : a r = some z)
    (x : α) (hx : x ∈ f r z) (m : ℕ) (hm : r.val < m) :
    x ∈ run (fun i s ys => ys ++ f i s) [] a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [run]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with he|he
    · subst m
      rw [dite_eq_left r.isLt,Fin.eta,ha]
      exact List.mem_append_right _ hx
    split
    · rename_i h
      cases a ⟨m,h⟩
      · exact ih he
      exact List.mem_append_left _ (ih he)
    exact ih he

namespace Plan
variable (L : Plan K σ G n b top) (a : History G σ)

theorem seen_of_pass (r : Fin G) (z : σ) (ha : a r = some z)
    (j : L.ι) (g : Gal(K/ℚ)) (B : Band) (G₀ : ℕ)
    (new : ∀ k : Fin 3, ∃ v ∈ L.ds r z, v.offers j g (slice3 G₀ B k)) :
    (L.tape a).includes j g B (Calendar.pad G₀) := by
  rw [L.tape_eq]
  intro D hD
  obtain ⟨k,rfl⟩ := (slice3_all G₀ B D).mpr hD
  obtain ⟨v,hv,ho⟩ := new k
  exact Tape.fresh L.init (L.instructions a) v (in_run L.ds a r z ha v hv G r.isLt) ho

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.seen_of_pass
