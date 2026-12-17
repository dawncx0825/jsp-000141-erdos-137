import ScalarFrameGSSweep

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Erdos137.Price Erdos137.Up
open scoped Classical BigOperators
noncomputable section

theorem prefix_block {T : Type} [Fintype T] (key : T → ℕ)
    (L : Fin (Fintype.card T) → ℝ) (f : ℕ → ℝ)
    (hf : ∀ l, f l = ∑ i : Reverse.Before (Fintype.card T) l, L i.val)
    (b : ℕ) :
    (∑ i, if key (arrange key i) = b then L i else 0) =
      f (depth key (arrange key) (b+1)) - f (depth key (arrange key) b) := by
  have he (j : ℕ) : f (depth key (arrange key) j) =
      ∑ i, if key (arrange key i) < j then L i else 0 := by
    rw [hf,← sum_filter]
    symm
    exact sum_subtype (p:=fun i : Fin (Fintype.card T) => i.val < depth key (arrange key) j)
      (univ.filter fun i => key (arrange key i) < j)
      (fun i => by rw [mem_filter,depth_iff key _ (arrange_mono key), and_iff_right (mem_univ _)]) L
  rw [he,he,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | ring

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {n : ℕ} (o : Option J → ℕ)

theorem block_count (I : Type) [Fintype I] (n : ℕ) (o : Option J → ℕ)
    (ho : Function.Injective o) (b : Option J) (a : ℝ) :
    let key := pureKey I n o
    (∑ i, if key (arrange key i) = o b+1 then a else 0) = blockSize n b * a := by
  intro key
  rw [Equiv.sum_comp (arrange key) (fun i => if key i = o b+1 then a else 0)]
  cases b <;> simp [key,pureKey,part,ho.eq_iff,blockSize,Fintype.sum_sum_type]

abbrev atBlock (I : Type) [Fintype I] (n : ℕ) (o : Option J → ℕ) (b : Option J)
    (i : FeeIndex I n J) := pureKey I n o (arrange (pureKey I n o) i) = o b+1

def blockDepth (I : Type) [Fintype I] (n : ℕ) (o : Option J → ℕ) (a : ℕ) :=
  depth (pureKey I n o) (arrange (pureKey I n o)) (a+1)

def onBlock (o : Option J → ℕ) (b : Option J) (p : FeeIndex I n J → ℝ) :=
  ∑ i, if atBlock I n o b i then p i else 0

theorem regroup (d H p : FeeIndex I n J → ℝ) (h : Option J → ℝ)
    (hstep : ∀ i, H i - d i = ∑ b, if atBlock I n o b i then h b else 0) :
    (∑ i, (H i-d i)*p i) = ∑ b, h b * onBlock o b p := by
  unfold onBlock
  simp_rw [hstep,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by
    by_cases e : atBlock I n o b i <;> simp [e]

end
end Erdos137.Scalar.Frame.Polar
