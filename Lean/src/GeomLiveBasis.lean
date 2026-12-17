import GeomLiveForms
import GeomSocketMap

/- The physical input of each occupied sheet is V times its
   unscaled letter. This gives the first-order correction with
   exactly the normalization in the local node bill. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField
open Joint.Endpoint.Split
open scoped Classical
attribute [local instance 1500] fChosen
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)

abbrev part (D : Type) [Fintype D] [DecidableEq D] (n q : ℕ) :=
  ↥(Clock.slice (D ⊕ G.Col) n q)

def place (x : Vec (Edge G (D := D) m n (q+1))) (s : part G D n q) :=
  ((amplitude G P g m κ s.val : ℂ)⁻¹) • run (embed (pieceSplit G m hk v).V)
    (Layer.view (exitAt G (D := D) m n q) x s)

def loader (n : ℕ) : ∀ q, Op (Edge G (D := D) m n q)
  | 0 => 0
  | q+1 => run (Layer.block (exitAt G (D := D) m n q)
      (fun s i j => (amplitude G P g m κ s.val : ℂ)⁻¹ *
        embed (pieceSplit G m hk v).V i j) 0)

omit [Fintype X] in
theorem load_view (x : Vec (Edge G (D := D) m n (q+1))) (s : part G D n q) :
    Layer.view (exitAt G (D := D) m n q) (loader G P g m hk v n (q+1) x) s =
      place G P g m hk v x s := by
  rw [loader,Layer.block_view]
  funext i
  simp [run_act,Hermite.act,place,mul_sum,mul_assoc]

omit [Fintype X] in
theorem load_all (x : Vec (Edge G (D := D) m n (q+1))) :
    loader G P g m hk v n (q+1) x =
      Layer.scatter (exitAt G (D := D) m n q) (place G P g m hk v x) := by
  funext i
  rcases Layer.row_cases (exitAt G (D := D) m n q) i with ⟨s,j,rfl⟩|h
  · rw [Layer.scatter_at]
    exact congrFun (load_view G P g m hk v x s) j
  rw [loader,Layer.block_apply_idle _ _ _ _ h,zero_mul,Layer.scatter_idle _ _ h]

theorem direct (x : Vec (Edge G (D := D) m n q))
    (hx : ∀ i : Edge G (D := D) m n q, i.val.2.val = 0 → x i = 0) :
    run (rightMat G P g m hk v n q) (loader G P g m hk v n q x) = x := by
  cases q with
  | zero =>
    rw [loader,LinearMap.zero_apply,map_zero]
    exact funext fun i => (hx i (by have := i.property; omega)).symm
  | succ q =>
    funext i
    rcases Layer.row_cases (exitAt G (D := D) m n q) i with ⟨s,j,rfl⟩|h
    · exact congrFun (recover G P g m hk v s _ _ (load_view G P g m hk v x s)) j
    have hz : i.val.2.val = 0 := by
      by_contra hn
      obtain ⟨⟨s,j⟩,hs⟩ := (second_iff (pin G D m) i).mpr (Nat.pos_of_ne_zero hn)
      exact Layer.inactive _ h s j hs.symm
    rw [hx _ hz,load_all,run_act,Hermite.act]
    refine sum_eq_zero fun j _ => ?_
    rw [rightMat]
    split
    · rename_i e; subst j; rw [Layer.scatter_idle _ _ h,mul_zero]
    rename_i e
    rw [Clock.output,Layer.block_idle _ _ _ h j,ite_eq_right e,zero_mul]

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.direct
