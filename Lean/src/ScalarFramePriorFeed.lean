import ScalarFramePriorBill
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

def LeavesAt (x : Q → P → X → Vec K n) (y : Q → P → X × Y → Vec K n)
    (weight : P → ℝ) (T : Finset P) (H : Q → ℝ) (a : P → 𝓞 K)
    (M : Read L.series (fun _ => A)) (M' : Read L.series (fun _ => A.prod N))
    (D : Read L.series (fun _ => N)) :=
  ∀ (W : World L.series) (z : W.Val (fun _ => X × Y)), W.Sees M' z →
    W.Sees M (fun i w => (z i w).1) ∧ W.Sees D (fun i w => (z i w).2) ∧
      ∀ q, entered (q:=q) a x y (W:=W) (fun i w => (z i w).1) z weight T (H q)

structure Twins (F : Fleet A x e H weight I d T J univ)
    (G : Fleet (A.prod N) y e H weight I d T J univ)
    (C : Q → Circuit K P n e weight I d T J) (h : ℝ) : Prop where
  old : Robust F.work
  fresh : Robust G.work
  v₁ : Verified F C
  v₂ : Verified G C
  typed₁ : ∀ q l i, A.Typed (I l i) (fun t => x q l t i)
  typed₂ : ∀ q l i, (A.prod N).Typed (I l i) (fun t => y q l t i)
  pos : ∀ q, 0 ≤ H q
  high : ∀ q, h ≤ levelTop (H q) d

def limited (L : ScaledModel v κ) (V : Read L.series (fun _ => A)) :=
  V.comap (B:=fun _ => F.work.env) (fun _ => F.work.proj) ⊔ F.work.aux.read L ⊔
    (outputs r (vector_typed F)).read L

theorem limited_ub {V : Read L.series (fun _ => A)}
    (ht : (M.read L).UB V (Asymptotic.const L.U δ)) :
    ((bill F r M).read L).UB (limited F r L V) (Asymptotic.const L.U δ) := by
  rw [bill,Test.read_add,Test.read_add,Test.read_pull]
  exact ((ht.comap (.of_forall fun _ => F.work.loc)).sup_right _).sup_right _

set_option maxHeartbeats 580000 in
theorem feed (hc : Twins F G C h) (ha : ∀ j, Allowed (∏ l ∈ T, a l) (r j).m)
    (ht : ∀ j, (r j).t ≤ h) {V : Read L.series (fun _ => A)}
    (hl : LeavesAt x y weight T H a V (M'.read L) (D.read L)) :
    Supply p G.work (limited F r L V) (D.read L) ((bill G r M').read L) := by
  intro W z hz hz₀
  let u := fun i t => (before p G.work (z i t)).1
  let w := fun i t => (z i t).1
  obtain ⟨⟨hm,hf⟩,ho⟩ := (bill_seen G r M' hz.assigns).mp hz
  obtain ⟨hs,hd,he⟩ := hl W _ hm
  have he' (i t) : F.work.proj (u i t) = (G.work.proj (w i t)).1 := proj_before p G.work _
  have hE (q) : entered (q:=q) a x y (W:=W) (fun i t => F.work.proj (u i t))
      (fun i t => G.work.proj (w i t)) weight T (H q) := by
    simp only [he']
    exact he q
  have hv := vector_at F G C u w a hc.v₁ hc.v₂ hc.typed₁ hc.typed₂ hz₀ hf hc.pos hc.high hE
  refine ⟨World.sees_sup.mpr ⟨World.sees_sup.mpr ⟨?_,hz₀⟩,?_⟩,hd⟩
  · refine (World.sees_comap (.of_forall fun _ => F.work.loc)).mpr ⟨hz₀.assigns,?_⟩
    change W.Sees V (fun i t => F.work.proj (u i t))
    simp only [he']
    exact hs
  exact restored_outputs r (vector_typed F) (vector_typed G) hz₀.assigns ha ht hv ho


end
end Erdos137.Scalar.Frame.Cold.Prior
