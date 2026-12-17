import Init

def localCode (c : Char) := c.val.toNat

theorem charCode : localCode 'λ' = 955 := by cbv
theorem finiteCode : ((17 : Fin 13).succ).val = 5 := by cbv
theorem folded : String.push (String.singleton ('A'.toLower)) (Char.ofNat 66) = "aB" := by cbv
theorem numbers : ((0x101 : UInt8).toNat, (-7 : Int).natAbs) = (1, 7) := by cbv
