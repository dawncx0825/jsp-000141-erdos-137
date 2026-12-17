import ScalarFrameTight

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up
open scoped Classical BigOperators
noncomputable section
variable {K P : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {n : ℕ}

def levelTop (h : ℝ) (d : ℕ) := (3:ℝ)^d * h

theorem level_step (h : ℝ) (d : ℕ) : levelTop h (d+1) = 3 * levelTop h d := by
  rw [levelTop,levelTop,pow_succ]; ring

abbrev Observation (W : World L.series) := W.Val (fun _ => 𝓞 K)

/-- A finite computation in the current world. Depth and support are
tracked even at gates with zero active leaves. -/
inductive Branch (W : World L.series) (e : ℝ) (weight : P → ℝ)
    (I : P → Fin n → Sector) (x : P → Fin n → Observation W) (h : ℝ) :
    ℕ → Finset P → Sector → Observation W → Prop
  | leaf {d} (l : P) (r : Fin n) (hw : weight l = 1/(2:ℝ)^d) :
      Branch W e weight I x h d {l} (I l r) (x l r)
  | gate {d S T} (a : Angle) (he : a.η ≤ e) (hd : Disjoint S T)
      {m : ℕ} {y z : Fin m → Observation W} {w : Observation W}
      (hy : ∀ i, Branch W e weight I x h (d+1) S a.left (y i))
      (hz : ∀ i, Branch W e weight I x h (d+1) T a.right (z i))
      (ht : W.Typed a.mid w)
      (hc : W.HasTapMod (output a) (levelTop h d) 0 (w - ∑ i, y i * z i)) :
      Branch W e weight I x h d (S ∪ T) a.mid w
  | add {d S J y z} (hy : Branch W e weight I x h d S J y)
      (hz : Branch W e weight I x h d S J z) : Branch W e weight I x h d S J (y+z)
  | smul {d S J y} (hy : Branch W e weight I x h d S J y) (z : 𝓞 K) :
      Branch W e weight I x h d S J (z • y)
  | tap {d S J y} (hy : W.HasTapMod (.full J) (levelTop h d) 0 y) :
      Branch W e weight I x h d S J y

def countAt (Q : P → Prop) (s : Finset P) := (s.filter Q).card

theorem count_split (Q : P → Prop) (S T : Finset P) (h : Disjoint S T) :
    countAt Q (S ∪ T) = countAt Q S + countAt Q T := by
  rw [countAt,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

variable {e h H : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {x : P → Fin n → Observation W} {d : ℕ} {S : Finset P} {J : Sector} {y : Observation W}

theorem Branch.emission [L.WindowLaws] (g : Gal(K/ℚ)) (Q : P → Prop) (p : Padding)
    (B : Band) (hk : 0 < κ) (he : e < 1) (hw : ∀ l, 0 < weight l)
    (ha : ∀ l, Q l → ∀ r, PaddedRead L W (I l r) p
      (B.scale (weight l * κ) (mul_pos (hw l) hk)) g H (x l r))
    (ht : ∀ l r, W.Typed (I l r) (x l r)) (hf : ∀ l r, W.At 0 (x l r))
    (hh : ∀ l d, weight l = 1/(2:ℝ)^d → p.z ≤ (1-e)^d ∧ levelTop h d ≤ H)
    (b : Branch W e weight I x h d S J y)
    {D : Band} (hc : tight e d (B.scale κ hk) D) :
    Emits L W g⁻¹ J D (countAt Q S) (levelTop h d) y := by
  induction b generalizing D with
  | @leaf d l r hw' =>
    by_cases hq : Q l
    · rw [show countAt Q {l} = 1 by rw [countAt,filter_true_of_mem (by simpa using hq),card_singleton]]
      exact (ha l hq r).emits (hh l d hw').2 (tight_fit hk (hw l) p hc hw' (hh l d hw').1)
    rw [show countAt Q {l} = 0 by rw [countAt,filter_false_of_mem (by simpa using hq),card_empty]]
    exact .idle (ht l r) (hf l r)
  | gate a he' hd _ _ ht' hc' ih ik =>
    rw [count_split _ _ _ hd]
    refine .gate ?_ ?_ ht' hc'
    · intro i
      rw [← level_step]
      exact ih i (tight_step hc a he' he)
    intro i
    rw [← level_step]
    exact ik i (tight_step hc a he' he)
  | add _ _ ih ik => exact .add (ih hc) (ik hc)
  | smul _ z ih => exact .smul (ih hc) z
  | tap hy => exact .tap hy

end
end Erdos137.Scalar.Frame.Cold
