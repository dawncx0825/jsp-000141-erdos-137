import UpTensorSplitInput
namespace Erdos137.Calibration
open NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open scoped Classical
noncomputable section
variable {K G A X Y : Type} [Field K] [NumberField K] {n : ℕ}
    (e : G × (Fin n ⊕ Fin n) ≃ A)

def splitIndex : ((G × Fin n) ⊕ (G × Fin n)) ≃ A :=
  (Equiv.prodSumDistrib G (Fin n) (Fin n)).symm.trans e

variable {D : A → Type}
  (E : X ≃ ∀ b : G × Fin n, D (e (b.1,.inl b.2)))
  (F : Y ≃ ∀ b : G × Fin n, D (e (b.1,.inr b.2)))

def splitBox : X × Y ≃ ∀ a, D a :=
  ((E.prodCongr F).trans (Equiv.sumPiEquivProdPi (fun s => D (splitIndex e s))).symm).trans
    (Equiv.piCongrLeft D (splitIndex e))

theorem splitBox_left (z : X × Y) (b : G × Fin n) :
    splitBox e E F z (e (b.1,.inl b.2)) = E z.1 b := by
  change splitBox e E F z (splitIndex e (.inl b)) = _
  unfold splitBox
  rw [Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]
  rfl

theorem splitBox_right (z : X × Y) (b : G × Fin n) :
    splitBox e E F z (e (b.1,.inr b.2)) = F z.2 b := by
  change splitBox e E F z (splitIndex e (.inr b)) = _
  unfold splitBox
  rw [Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]
  rfl

variable [DecidableEq G] [DecidableEq A]
    (f : (G × Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (g : (G × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

omit [NumberField K] in
theorem splice_coordinates (z : ∀ a, D a → 𝓞 K)
    (hl : ∀ b x, f (Pi.single b 1) x = z (e (b.1,.inl b.2)) (E x b))
    (hr : ∀ b y, g (Pi.single b 1) y = z (e (b.1,.inr b.2)) (F y b))
    (a : A) (u : X × Y) :
    splice e f g (Pi.single a 1) u = z a (splitBox e E F u a) := by
  obtain ⟨b,rfl⟩ := (splitIndex e).surjective a
  cases b with
  | inl b =>
    change splice e f g (Pi.single (e (b.1,.inl b.2)) 1) u =
      z (e (b.1,.inl b.2)) (splitBox e E F u (e (b.1,.inl b.2)))
    rw [splice_left,splitBox_left]; exact hl b u.1
  | inr b =>
    change splice e f g (Pi.single (e (b.1,.inr b.2)) 1) u =
      z (e (b.1,.inr b.2)) (splitBox e E F u (e (b.1,.inr b.2)))
    rw [splice_right,splitBox_right]; exact hr b u.2

omit [NumberField K] in
theorem splice_typed {B : Env X} {C : Env Y} {J : Sector}
    (hl : ∀ b, B.Typed J (f (Pi.single b 1))) (hr : ∀ b, C.Typed J (g (Pi.single b 1)))
    (a : A) : (B.prod C).Typed J (splice e f g (Pi.single a 1)) := by
  obtain ⟨b,rfl⟩ := (splitIndex e).surjective a
  cases b with
  | inl b =>
    change (B.prod C).Typed J (splice e f g (Pi.single (e (b.1,.inl b.2)) 1))
    rw [splice_left]
    exact fun _ _ h => hl b h.1
  | inr b =>
    change (B.prod C).Typed J (splice e f g (Pi.single (e (b.1,.inr b.2)) 1))
    rw [splice_right]
    exact fun _ _ h => hr b h.2

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.splice_coordinates
#print axioms Erdos137.Calibration.splice_typed
