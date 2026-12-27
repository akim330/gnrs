import Proofs.Combinatorics.GNRSStripFence
import Proofs.Combinatorics.GNRSChannelAnnulusBelt
import Proofs.Combinatorics.GNRSChannelAnnulusShift
import Proofs.Combinatorics.GNRSDiscFlat

/-!
# The available rows of a planar collar

Use the society graph on S. Up to a complete row t the graph
lies in the indicated planar side of the active circuit. A move
out of that open part must step onto row t. Each open part lies
in K, which is useful when two separate disks are in play.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G H P : SimpleGraph V} {n d a b c t r : ℕ}
    {U : Channel G n d} {S K B D : Set V} {x y : V}

/-- The channel has already been shifted and restricted to the
chosen host. Wheel c is the active rim, wheel a the lower limit. -/
structure Survey (U : Channel G n d) (S K : Set V) (a c : ℕ) where
  P : SimpleGraph V
  openSide : ℕ → Set V
  pos : 1 ≤ a
  space : a+8 ≤ c
  size : c ≤ d
  clear : Clear P Set.univ (U.wheel c).rim
  available : U.band a (c-a) ⊆ S
  inside : ∀ t, a ≤ t → t < c → openSide t ⊆ K
  later : ∀ t, a ≤ t → t < c → U.band (t+1) (c-(t+1)) ⊆ openSide t
  earlier : ∀ t, a ≤ t → t < c → ∀ r ≤ t,
    Disjoint (openSide t) (nodes (U.wheel r).rim)
  step : ∀ t, a ≤ t → t < c → ∀ ⦃x y⦄, x ∈ openSide t → x ∈ S → y ∈ S →
    G.Adj x y → P.Adj x y ∧ (y ∈ openSide t ∨ y ∈ (U.wheel t).rim)

namespace Survey

variable (s : Survey U S K a c)
include s

lemma side (at' : a ≤ t) (tr : t < r) (rc : r ≤ c) :
    nodes (U.wheel r).rim ⊆ s.openSide t :=
  fun _ m => s.later _ at' (by omega) (.inl ⟨r,tr,by omega,m⟩)

lemma used (ar : a ≤ r) (rc : r ≤ c) : U.band r (c-r) ⊆ S := by
  rintro x (⟨q,h,k,z⟩|⟨q,h,k,i,z⟩)
  · exact s.available (.inl ⟨q,by omega,by omega,z⟩)
  exact s.available (.inr ⟨q,by omega,by omega,i,z⟩)

lemma located (ar : a < r) (rc : r ≤ c) : U.band r (c-r) ⊆ s.openSide a := by
  rintro x (⟨q,h,k,z⟩|⟨q,h,k,i,z⟩)
  · exact s.later _ le_rfl (by omega) (.inl ⟨q,by omega,by omega,z⟩)
  exact s.later _ le_rfl (by omega) (.inr ⟨q,by omega,by omega,i,z⟩)

lemma interior (ar : a < r) (rc : r ≤ c) : U.band r (c-r) ⊆ K :=
  (s.located ar rc).trans (s.inside _ le_rfl (by omega))

lemma planar (ar : a < r) (rc : r ≤ c) (sub : B ⊆ U.band r (c-r))
    (conn : (G.induce B).Connected) : (s.P.induce B).Connected :=
  conn.mono (fun u v e => (s.step _ le_rfl (by omega) (s.located ar rc (sub u.property))
    (s.used ar.le rc (sub u.property)) (s.used ar.le rc (sub v.property)) e).1)

lemma wheel (at' : a < t) (tc : t ≤ c) : (s.P.induce (nodes (U.wheel t).rim)).Connected :=
  s.planar at' tc (fun _ m => .inl ⟨t,le_rfl,by omega,m⟩) (U.wheel t).circuit.connected

/-- Apply a fence test inside the local graph on D. -/
lemma localize {A : List V} {C O : Set V} {u v : V} (at' : a ≤ t) (tc : t < c)
    (sub : D ⊆ S) (active : nodes A ⊆ D) (listed : nodes A ⊆ nodes (U.wheel c).rim)
    (f : Fence s.P C O A u v) (touch : D ∩ C ⊆ nodes (U.wheel t).rim) :
    BendSide (Steiner.internal G D) s.P D (s.openSide t) (nodes (U.wheel t).rim)
      C O A u v := by
  refine ⟨f,fun _ m => ⟨active m,s.side at' tc le_rfl (listed m)⟩,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ m h =>
      Set.disjoint_left.mp (s.earlier t at' tc _ le_rfl) m.2 (touch ⟨m.1,h⟩)
  intro x y h e
  have p := s.step t at' tc h.2 (sub h.1) (sub e.2.2) e.1
  exact ⟨p.1,e.2.2,p.2⟩

end Survey

#print axioms Survey
#print axioms Survey.side
#print axioms Survey.used
#print axioms Survey.located
#print axioms Survey.interior
#print axioms Survey.planar
#print axioms Survey.wheel
#print axioms Survey.localize
end GNRS.Strip
