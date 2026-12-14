import Mathlib

open SimpleGraph
open scoped Sym2

def deleteVertices {n : ℕ} (G : SimpleGraph (Fin n)) (removed : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ removed} :=
  G.induce {v | v ∉ removed}

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

def hasSoltesProperty {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ x : Fin n,
    (deleteVertices G {x}).Connected ∧ doubledWiener (deleteVertices G {x}) = doubledWiener G

def wishpool_target_prop : Prop :=
  hasSoltesProperty (cycleGraph 11)
