import PriceChannel
import PriceMove
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset Setting
open scoped Classical
noncomputable section
variable {E X I : Type} [Field E] [Fintype I] {S C : I → Type}
    (T : ∀ i, ℕ → Request (S i) (C i) X) (m : I → ℕ)
    (s : ∀ i, S i ⊕ X) (h : ℕ)

abbrev Opened := {p : Channels m // h ≤ (T p.1 p.2).sink.inlet (s p.1)}

def sole {i : I} {u : S i} (hi : s i = .inl u)
    (hout : ∀ j, j ≠ i → ∃ x, s j = .inr x) (hh : 0 < h) :
    Stage.ActiveAux (T i) (m i) u h ≃ Opened T m s h := by
  let f : Stage.ActiveAux (T i) (m i) u h → Opened T m s h :=
    fun a => ⟨⟨i,a.val⟩,by change h ≤ (T i a.val).sink.inlet (s i); rw [hi];exact a.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    have he : (⟨i,a.val⟩:Channels m) = ⟨i,b.val⟩ := congrArg Subtype.val e
    exact Subtype.ext (by simpa using he)
  · rintro ⟨⟨j,b⟩,hb⟩
    change h ≤ (T j b).sink.inlet (s j) at hb
    by_cases e : j = i
    · subst j
      rw [hi] at hb
      exact ⟨⟨b,hb⟩,rfl⟩
    obtain ⟨x,hx⟩ := hout j e
    rw [hx,Cabinet.external_zero] at hb
    omega

theorem closed (he : ∀ i, ∃ x, s i = .inr x) (hh : 0 < h) : IsEmpty (Opened T m s h) := by
  constructor
  rintro ⟨⟨i,a⟩,ha⟩
  change h ≤ (T i a).sink.inlet (s i) at ha
  obtain ⟨x,hx⟩ := he i
  rw [hx,Cabinet.external_zero] at ha
  omega

variable {T m} {D : ∀ i, ℕ → Request (S i) (C i) X} {N : ℕ}
    (F : ∀ i, (Fin (m i) → E) →ₗ[E] (Space E N × (Fin (m i) → E)))
    (R : Space E N ≃ₗ[E] Space E N)

theorem none_open (he : ∀ i, ∃ x, s i = .inr x) (hh : 0 < h) :
    Vol (groupCut (T:=T) (D:=D) F R s h (fun _ => 0)) 1 := by
  letI := closed T m s h he hh
  letI := closed D m s h he hh
  letI : IsEmpty (Live (fun _ : Fin (2*N+1) => 0) h) :=
    ⟨fun i => (not_le.mpr hh) i.property⟩
  refine ⟨Equiv.equivOfIsEmpty _ _,?_⟩
  rw [det_isEmpty]
  simp

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.none_open
