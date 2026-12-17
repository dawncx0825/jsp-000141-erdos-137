import ScalarLiftUnit

namespace Erdos137.Scalar
open Module LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def Signed (a b : V) := a = b ∨ a = -b

namespace Signed
theorem neg {a b : V} (h : Signed a b) : Signed (-a) b := by
  unfold Signed at *
  rcases h with h|h <;> simp [h]
theorem zero {a b : V} (h : Signed a b) : a = 0 ↔ b = 0 := by
  rcases h with h|h <;> simp [h]
end Signed

/-- The first nonzero block agrees up to sign. The projections
in later blocks can be arbitrary. -/
def Leads : List V → List V → Prop
  | [], [] => True
  | x::xs, y::ys => Signed x y ∧ (x = 0 → Leads xs ys)
  | _,_ => False

theorem Leads.join {a b c d : List V} (h : Leads a b)
    (k : (∀ v ∈ a, v = 0) → Leads c d) : Leads (a++c) (b++d) := by
  induction a generalizing b with
  | nil =>
    cases b
    · exact k (by simp)
    · contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      rw [Leads] at h
      apply And.intro h.1
      intro hx
      exact ih (h.2 hx) (fun z => k (List.forall_mem_cons.mpr ⟨hx,z⟩))

theorem Leads.cut {a b c d : List V} (h : Leads (a++c) (b++d))
    (hlen : a.length = b.length) :
    Leads a b ∧ ((∀ v ∈ a, v = 0) → Leads c d) := by
  induction a generalizing b with
  | nil =>
    cases b
    · exact ⟨trivial,fun _ => h⟩
    · contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      simp only [List.cons_append,Leads] at h
      refine ⟨⟨h.1,fun hx => (ih (h.2 hx) hlen).1⟩,?_⟩
      intro hz
      rw [List.forall_mem_cons] at hz
      exact (ih (h.2 hz.1) hlen).2 hz.2

namespace Chain
def vals (fs : List (U →ₗ[K] V)) (x : U) : List V := fs.map (fun f => f x)

@[simp] theorem vals_append (fs gs : List (U →ₗ[K] V)) (x : U) :
    vals (fs++gs) x = vals fs x ++ vals gs x := List.map_append

@[simp] theorem vals_cons (fs : List (U →ₗ[K] V)) (f : U →ₗ[K] V) (x : U) :
    vals (f::fs) x = f x :: vals fs x := rfl

@[simp] theorem vals_nil (x : U) : vals ([] : List (U →ₗ[K] V)) x = [] := rfl

@[simp] theorem vals_carry (fs : List (U →ₗ[K] V)) (x : U × V) :
    vals (carry fs) x = vals fs x.1 := by simp [vals,carry,Function.comp_def]

theorem vals_zero (fs : List (U →ₗ[K] V)) (x : U) :
    (∀ v ∈ vals fs x, v = 0) ↔ ∀ f ∈ fs, f x = 0 := by simp [vals]

theorem vals_add {fs : List (U →ₗ[K] V)} (x : U) {y : U} (hy : ∀ f ∈ fs, f y = 0) :
    vals fs (x+y) = vals fs x :=
  List.map_congr_left fun f hf => by simp [hy f hf]

variable [FiniteDimensional K V] {A : Chain K V S} {us fs gs : List (A.U →ₗ[K] V)}
  {ts xs ys : List (S → Submodule K V)}

theorem Built.device (b : Built A us fs gs ts xs ys) : A.Device fs gs xs ys := by
  induction b with
  | start L => exact device_start L
  | up _ M _ ih => exact ih.raise M
  | down _ M _ ih => exact ih.lower M

theorem Built.inputs (b : Built A us fs gs ts xs ys) : Route A.input ⊤ ⊥ us ts := by
  induction b with
  | start L =>
    change Route L ⊤ ⊥ [LinearMap.id] [L]
    refine .cons _ (fun v => ⟨v,Submodule.mem_top,rfl⟩) ?_ ?_ (.nil _)
    · simp
    · intro s
      rw [top_inf_eq,Submodule.map_id]
  | up _ M _ ih => exact incoming ih M
  | down _ M _ ih => exact incoming ih M

end Chain
end
end Erdos137.Scalar
