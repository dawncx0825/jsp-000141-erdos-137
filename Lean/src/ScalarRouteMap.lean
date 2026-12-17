import ScalarCircuit
import Mathlib.LinearAlgebra.Dimension.Constructions

/- A Route from top to bottom is a genuine isomorphism of the
underlying coordinate spaces. Thus the work bounds can be read on
arbitrary packet coordinates without choosing independent lifts. -/
namespace Erdos137.Scalar
open Module LinearMap Finset
noncomputable section

namespace Route
variable {K V U S : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {L : S → Submodule K U}
    {fs gs : List (U →ₗ[K] V)} {ts ds : List (S → Submodule K V)}

theorem length {A B : Submodule K U} (h : Route L A B fs ts) : fs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp only [List.length_cons,ih]

def coords (fs : List (U →ₗ[K] V)) : U →ₗ[K] (Fin fs.length → V) := pi fs.get

theorem injective (h : Route L ⊤ ⊥ fs ts) : Function.Injective (coords fs) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  apply (h.kernel x Submodule.mem_top).mp
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
  exact congrFun (LinearMap.mem_ker.mp hx) i

theorem work_eq (e : Energy V) (fs : List (U →ₗ[K] V)) (x : U) :
    Chain.work e fs x = ∑ i, e.e (coords fs x i) := by
  induction fs with
  | nil => simp [Chain.work]
  | cons f fs ih =>
    rw [Chain.work_cons,ih]
    simp only [List.length_cons,Fin.sum_univ_succ,coords,pi_apply,List.get_cons_zero]
    rfl

variable [FiniteDimensional K U] [FiniteDimensional K V]

def equiv (h : Route L ⊤ ⊥ fs ts) : U ≃ₗ[K] (Fin fs.length → V) :=
  LinearEquiv.ofInjectiveOfFinrankEq (coords fs) h.injective (by
    have hd := h.path.length
    rw [finrank_bot,add_zero,finrank_top] at hd
    rw [Module.finrank_pi_fintype,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,h.length]
    exact hd.symm)

def bridge (h : Route L ⊤ ⊥ fs ts) (k : Route L ⊤ ⊥ gs ds) :=
  h.equiv.symm.trans k.equiv

theorem bridge_le (h : Route L ⊤ ⊥ fs ts) (k : Route L ⊤ ⊥ gs ds)
    (e : Energy V) (C : ℝ) (hc : ∀ x, Chain.work e gs x ≤ C*Chain.work e fs x)
    (x : Fin fs.length → V) :
    (∑ i, e.e (h.bridge k x i)) ≤ C*(∑ i, e.e (x i)) := by
  have hh := hc (h.equiv.symm x)
  rw [work_eq,work_eq] at hh
  have he : coords fs (h.equiv.symm x) = x := h.equiv.apply_symm_apply x
  rw [he] at hh
  exact hh

end Route

namespace Sink.Circuit
variable {K S : Type} [Field K] {xs ys : List (S → ℕ)} {n : ℕ} (C : Circuit K S xs ys n)

def transport := C.input.bridge C.output

theorem transport_le (e : Energy K) (x : Fin C.a.length → K) :
    (∑ i, e.e (C.transport x i)) ≤ 4^n * (∑ i, e.e (x i)) :=
  C.input.bridge_le C.output e _ (C.bound e) x

end Sink.Circuit
end
end Erdos137.Scalar
