import ScalarFrameOutputTape

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet Profile
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

/- At a common input depth the literal output is recovered without
the factor of three between successive levels used for mixed increments. -/
set_option maxHeartbeats 600000 in
theorem term_depth {x : P → Data W K n} {y : Data W K n}
    {C : Circuit K P n e weight I d T J} (ht : 0 ≤ t)
    (hh : t ≤ levelTop h d) (hy : Term W x h C y)
    (hx : ∀ l ∈ T, W.At (up t) (x l)) : W.At (up t) y := by
  induction C generalizing y with
  | leaf l hw hi M =>
    change y = (fun i w j => lin (M j) (x l i w)) at hy
    subst y
    exact (hx l (by simp)).map (fun _ r j => lin (M j) r)
  | @gate d A B a he hd C D M ih ik =>
    obtain ⟨r,s,hr,hs,hty,hfl,hc⟩ := hy
    have hnext : t ≤ levelTop h (d+1) := by rw [level_step]; linarith
    have h₁ := ih hnext hr (fun l hl => hx l (mem_union_left _ hl))
    have h₂ := ik hnext hs (fun l hl => hx l (mem_union_right _ hl))
    refine World.at_pi.mpr fun j => ?_
    let o := fun i w => y i w j
    let z := fun i w => M.prod (r i w) (s i w) j
    have ho : W.Typed (output a).J o := hty.map (fun _ b => b j)
    have hz : W.At (up t) z := (h₁.pair h₂).map (fun _ b => M.prod b.1 b.2 j)
    have hn : (fun i w => M.prod (r i w) (s i w) j - y i w j) + o = z :=
      funext fun i => funext fun w => sub_add_cancel _ _
    have hu := (hc j).typed.add (ho.mono (output a).le)
    have hf := (hc j).floor.add (hfl.map (fun _ b => b j))
    change W.At 0 ((fun i w => M.prod (r i w) (s i w) j - y i w j) + o) at hf
    rw [hn] at hu hf
    have hz' : W.HasTapMod (output a) t 0 z :=
      World.hasTapMod_of_at hu hf hz (by simp)
    exact ((hz'.sub ((hc j).mono hh)).congr (.of_forall fun i => funext fun w =>
      show z i w - (z i w - o i w) = o i w from sub_sub_cancel _ _)).at_exact ho

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms term_depth
