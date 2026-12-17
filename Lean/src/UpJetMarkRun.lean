import UpJetMarkTape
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
    (a : History G σ)

theorem run_member (m : ℕ) (x : α)
    (h : x ∈ run (fun i s ys => ys ++ f i s) [] a m) :
    ∃ (r : Fin G) (z : σ), r.val < m ∧ a r = some z ∧ x ∈ f r z := by
  induction m with
  | zero => simp [run] at h
  | succ m ih =>
    have prev (hx : x ∈ run (fun i s ys => ys ++ f i s) [] a m) :
        ∃ (r : Fin G) (z : σ), r.val < m+1 ∧ a r = some z ∧ x ∈ f r z := by
      obtain ⟨r,z,hr,hz,hy⟩ := ih hx
      exact ⟨r,z,Nat.lt_succ_of_lt hr,hz,hy⟩
    rw [run] at h
    split at h
    · rename_i hm
      cases he : a ⟨m,hm⟩ with
      | none => rw [he] at h; exact prev h
      | some z =>
        rw [he] at h
        rcases List.mem_append.mp h with hx|hx
        · exact prev hx
        exact ⟨⟨m,hm⟩,z,Nat.lt_succ_self m,he,hx⟩
    exact prev h

theorem run_pairwise (R : α → α → Prop)
    (inner : ∀ r z, (f r z).Pairwise R)
    (cross : ∀ r s : Fin G, r < s → ∀ z w, ∀ u ∈ f r z, ∀ v ∈ f s w, R u v)
    (m : ℕ) : (run (fun i s ys => ys ++ f i s) [] a m).Pairwise R := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run]
    split
    · rename_i hm
      cases a ⟨m,hm⟩ with
      | none => exact ih
      | some w =>
        apply List.pairwise_append.mpr
        refine ⟨ih,inner _ _,?_⟩
        intro u hu v hv
        obtain ⟨r,z,hlt,_,h⟩ := run_member f a m u hu
        exact cross r ⟨m,hm⟩ hlt z w u h v hv
    exact ih

theorem run_total (F : α → ℕ) (B : ℕ) (h : ∀ r z, ((f r z).map F).sum ≤ B)
    (m : ℕ) : ((run (fun i s ys => ys ++ f i s) [] a m).map F).sum ≤ m*B := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run,Nat.succ_mul]
    split
    · rename_i hm
      cases a ⟨m,hm⟩ with
      | none => exact ih.trans (Nat.le_add_right _ _)
      | some w =>
        simpa only [List.map_append,List.sum_append] using Nat.add_le_add ih (h ⟨m,hm⟩ w)
    exact ih.trans (Nat.le_add_right _ _)

theorem run_length (B : ℕ) (h : ∀ r z, (f r z).length ≤ B)
    (m : ℕ) : (run (fun i s ys => ys ++ f i s) [] a m).length ≤ m*B := by
  have hF (l : List α) : (l.map (fun _ => (1:ℕ))).sum = l.length := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,add_comm]
  rw [← hF]
  exact run_total f a _ B (fun r z => by rw [hF]; exact h r z) m
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms run_member
#print axioms run_pairwise
#print axioms run_total
#print axioms run_length
