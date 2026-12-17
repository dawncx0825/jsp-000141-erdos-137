import UpChebPriceBoard
import UpChebDiff
import PricePriorBasal
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Taps Erdos137.Taps.Panel
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  {X Z : Type} [Finite X] [Nonempty X] [Fintype Z] {A : Env X}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}
  (B : Board I J Z E A n)
  (ht : ∀ k i, A.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))
  {M : Type} {K : Sector} {f : X → M} {H : ℝ}
  (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ) (d : Z → ℝ)
  (hs : B.spaced o d) (d₀ : Z → ℝ)

theorem raw_seen {v : FinPlace E} {κ : ℝ} {S : ScaledModel v κ}
    {W : World S.series} {z : W.Val (fun _ => X)}
    {ι : Type} [Fintype ι] (Y : Bundle E ι A)
    (ha : W.Assigns (fun _ => A) z) (hp : W.At (up H) (fun i w => f (z i w)))
    (hh : Y.top ≤ H)
    (he : ∀ i, ∃ g : M → 𝓞 E, ∀ x, Y.y x i = g (f x)) :
    W.Sees ((Y.taps 0).read S) z := by
  apply (Y.tapped ha 0).mpr
  intro i
  obtain ⟨g,hg⟩ := he i
  rw [sub_zero]
  have hi := ha.typed (.of_forall fun _ => Y.typed.post (fun y => y i))
  have hi' := ha.zero.map (fun _ x => Y.y x i)
  refine (World.hasTapMod_of_at (c:=Y.cut) (m:=0) (a:=up H) hi hi' ?_ (by simp)).mono hh
  simpa only [Function.comp_apply,hg] using hp.map (fun _ => g)

variable [IsGalois ℚ E]
def attachment :=
  B.diffTest L o d hs ht + Family.taps B.bundle 0 + basal (boardValues_typed B ht) d₀

theorem attach_pure : (attachment B ht L o d hs d₀).Pure := by
  exact (Test.all_add ..).mpr ⟨(Test.all_add ..).mpr
    ⟨B.diff_pure L o d hs ht,Family.pure _⟩,(basal_taps _ _).pure⟩

set_option maxHeartbeats 1500000 in
theorem attach_upper (v : FinPlace E) (hf : A.Typed K f) (hh : 0 ≤ H)
    (hd : ∀ i, d i ≤ H) (hd₀ : ∀ i, d₀ i ≤ H)
    (F : Z → M → I ⊕ Coordinates n J → 𝓞 E)
    (he : ∀ i, boardValues B i = F i ∘ f) :
    WarmUB v 0 (attachment B ht L o d hs d₀) 0 (rawSize K f H) := by
  intro S
  rw [attachment,Test.read_zero,Test.read_add,Test.read_add]
  refine (literal_ub S hf hh).mono (sup_le (sup_le ?_ ?_) ?_) le_rfl
  · rw [Board.diffTest,Family.taps,Test.read_sum]
    refine Finset.sup_le fun k _ => Read.le_iff.mpr fun W z hz => ?_
    refine raw_seen _ hz.assigns (World.sees_tap.mp hz).2 (hd k) fun i => ?_
    let a := pureMatrix L (.inl i)
    refine ⟨fun y => ∑ j, a j * F k y j,fun x => ?_⟩
    change B.Φ k a x = _
    rw [← boardValues_value,he]
    rfl
  · rw [Family.taps,Test.read_sum]
    refine Finset.sup_le fun k _ => Read.le_iff.mpr fun W z hz => ?_
    refine raw_seen _ hz.assigns (World.sees_tap.mp hz).2 ?_ ?_
    · rcases k with k|⟨k,j⟩
      · exact ((le_add_of_nonneg_right zero_le_one).trans (hs.1 k none)).trans (hd k)
      exact ((le_add_of_nonneg_right zero_le_one).trans (hs.1 k (some j))).trans (hd k)
    intro i
    rcases k with k|⟨k,j⟩
    · refine ⟨fun y => F k y (.inr (.inl i)),fun x => ?_⟩
      exact (boardValues_right B k x (.inl i)).symm.trans
        (congrFun (congrFun (he k) x) _)
    refine ⟨fun y => F k y (.inr (.inr j)),fun x => ?_⟩
    exact (boardValues_right B k x (.inr j)).symm.trans (congrFun (congrFun (he k) x) _)
  rw [basal,Test.read_sum]
  refine Finset.sup_le fun i _ => Read.le_iff.mpr fun W y hy => ?_
  have ha := hy.assigns
  refine (stamp_iff _ ha _ _).mpr fun j => ?_
  have hr := ha.typed (.of_forall fun _ => (boardValues_typed B ht i).post (fun r => r j))
  have hr' := ha.zero.map (fun _ a => boardValues B i a j)
  refine (World.hasTapMod_of_at (c:=B.c i) (m:=0) (a:=up H) hr hr' ?_ (by simp)).mono (hd₀ i)
  rw [he i]
  exact (World.sees_tap.mp hy).2.map (fun _ a => F i a j)
end
end Erdos137.Price
#print axioms Erdos137.Price.attach_upper
