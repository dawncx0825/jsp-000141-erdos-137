import ScalarFramePriorFeed
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} [Fintype Q] {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}



variable {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y} {y : Q → P → X × Y → Vec K n}
  (F : Fleet A x e H weight I d T J univ) (G : Fleet (A.prod N) y e H weight I d T J univ)
  (C : Q → Circuit K P n e weight I d T J)

variable {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)

variable (a : P → 𝓞 K) (p : Product F.work) {δ : ℝ} {M : Test K A}
  {M' : Test K (A.prod N)} {D : Test K N}

open Profile
variable {b b' ε : ℝ}

def Shift (v : FinPlace K) (κ δ : ℝ) (a : P → 𝓞 K)
    (x : Q → P → X → Vec K n) (y : Q → P → X × Y → Vec K n)
    (weight : P → ℝ) (T : Finset P) (H : Q → ℝ)
    (M : Test K A) (M' : Test K (A.prod N)) (D : Test K N) :=
  ∀ L : ScaledModel v κ, ∃ V : Read L.series (fun _ => A),
    (M.read L).UB V (Asymptotic.const L.U δ) ∧ LeavesAt x y weight T H a V (M'.read L) (D.read L)

theorem build_update (hc : Twins F G C h) (ha : ∀ j, Allowed (∏ l ∈ T, a l) (r j).m)
    (ht : ∀ j, (r j).t ≤ h) (hl : Shift v κ δ a x y weight T H M M' D) :
    Update p G.work v κ (bill F r M) D (bill G r M') δ where
  old := hc.old
  fresh := hc.fresh
  present _ := bill_present G r M'
  decode L := by
    obtain ⟨V,hv,hs⟩ := hl L
    exact ⟨_,limited_ub F r hv,feed F G C r a p hc ha ht hs⟩

def amount (B : WindowPrice.System K) (M : Test K A) (b : ℝ) :=
  B.C.cost (bill F r M) - F.work.base - b

theorem move [Profiles] (B : WindowPrice.System K) (hk : 0 < κ)
    (hm : M.Pure) (hm' : M'.Pure) (hd : D.Taps) (hc : Twins F G C h)
    (ha : ∀ j, Allowed (∏ l ∈ T, a l) (r j).m) (ht : ∀ j, (r j).t ≤ h)
    (hl : Shift v κ δ a x y weight T H M M' D)
    (hb : b' - b ≤ B.C.cost D + ε) :
    amount F r B M b ≤ amount G r B M' b' +
      (F.work.err + δ + κ * (M.fee / v.place.weight) + ε) := by
  let p := hc.old.prod.some
  have hr := compare p G.work B hk (bill_pure F r M hm) hd (bill_pure G r M' hm')
    (build_update F G C r a p hc ha ht hl) hb
  rw [bill_fee] at hr
  exact hr

theorem telescope (fee cost : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, cost i ≤ cost (i+1) + fee i) :
    cost 0 ≤ cost n + ∑ i ∈ range n, fee i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih fun i hi => h i (Nat.lt_succ_of_lt hi),h n (Nat.lt_succ_self _)]

end
end Erdos137.Scalar.Frame.Cold.Prior
