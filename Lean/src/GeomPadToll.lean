import GeomPrelude

/- The empty initial edge consumes no additional residual. The first
   root is split proportionally, all occupied slots have unchanged
   cumulative height and cumulative score. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)

theorem pad_toll [L.WindowLaws] [Bose] (i : D) (a : P.Piece i)
    {u B t : ℝ} (z : Column (N+2) 0 u B) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : z.H = (S.curve T i a).H)
    (h₀ : z.H - z.h 0 = t * (z.H - (S.curve T i a).level 0))
    (hl : ∀ j : Fin (N+1), z.h (j.val+1) = (S.curve T i a).level j)
    (hd : ∀ j : Fin (N+2), z.d j.val =
      increment (prepend (t * ((S.curve T i a).Q + (S.curve T i a).slope 0))
        (fun k => (S.curve T i a).Q + (S.curve T i a).slope k)) j) :
    toll L a.val z.base ≤ excess R i := by
  apply column_toll R i a z hh
  intro m hm
  let f := fun j => (S.curve T i a).Q + (S.curve T i a).slope j
  have he (j : Fin (N+2)) :
      (∑ k ∈ range (j.val+1), z.d k) = prepend (t * f 0) f j := by
    have hi : (∑ k ∈ range (j.val+1), z.d k) = ∑ k ∈ Iic j, z.d k.val := by
      symm
      exact sum_bij (fun k _ => k.val) (fun k h => mem_range.mpr (Nat.lt_succ_of_le
        (Fin.le_iff_val_le_val.mp (mem_Iic.mp h))))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k h => ⟨⟨k,lt_of_lt_of_le (mem_range.mp h) j.isLt⟩,
          mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ (mem_range.mp h))),rfl⟩)
        (fun _ _ => rfl)
    rw [hi]
    exact (sum_congr rfl fun k _ => hd k).trans (sum_increment _ _)
  cases m with
  | zero =>
    refine ⟨0,t,ht,ht',h₀,?_⟩
    simpa only [Fin.val_zero,prepend,Fin.cases_zero,f] using he 0
  | succ j =>
    let k : Fin (N+1) := ⟨j,by omega⟩
    refine ⟨k,1,zero_le_one,le_rfl,?_,?_⟩
    · rw [one_mul,← hl k]
    · rw [one_mul]
      simpa only [Fin.val_succ,prepend,Fin.cases_succ,k,f] using he k.succ

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.pad_toll
