import Vulnology.CWE.PriorLockCheck

namespace VulnologyTests.Proofs.PriorLockCheck

theorem case_414_no_applicable_lock : (
open CWE in ¬ MissingLockCheck (⟨1,some 2⟩ : LockOperation Nat Nat) ([] : List (LockPresenceObservation Nat Nat)) (⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩ : EventOrder.Strict Nat) (fun _ _ => True) (fun _ _ => [])
) :=
show (open CWE in ¬ MissingLockCheck (⟨1,some 2⟩ : LockOperation Nat Nat) ([] : List (LockPresenceObservation Nat Nat)) (⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩ : EventOrder.Strict Nat) (fun _ _ => True) (fun _ _ => [])) from by simp [CWE.MissingLockCheck, CWE.LockOperation.atUse]

theorem case_414_negative_observation : (
open CWE in ¬ MissingLockCheck (⟨1,some 2⟩ : LockOperation Nat Nat) ([⟨1,0,false⟩] : List (LockPresenceObservation Nat Nat)) (⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩ : EventOrder.Strict Nat) (fun _ _ => True) (fun _ _ => [1])
) :=
show (open CWE in ¬ MissingLockCheck (⟨1,some 2⟩ : LockOperation Nat Nat) ([⟨1,0,false⟩] : List (LockPresenceObservation Nat Nat)) (⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩ : EventOrder.Strict Nat) (fun _ _ => True) (fun _ _ => [1])) from by simp [CWE.MissingLockCheck, CWE.LockOperation.atUse]

theorem case_414_same_moment : (
open CWE in MissingLockCheck (⟨1,some 2⟩ : LockOperation Nat Nat) ([⟨1,2,true⟩] : List (LockPresenceObservation Nat Nat)) (⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩ : EventOrder.Strict Nat) (fun _ _ => True) (fun _ _ => [1])
) :=
show (open CWE in MissingLockCheck (⟨1,some 2⟩ : LockOperation Nat Nat) ([⟨1,2,true⟩] : List (LockPresenceObservation Nat Nat)) (⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩ : EventOrder.Strict Nat) (fun _ _ => True) (fun _ _ => [1])) from by simp [CWE.MissingLockCheck, CWE.LockOperation.atUse]

end VulnologyTests.Proofs.PriorLockCheck
