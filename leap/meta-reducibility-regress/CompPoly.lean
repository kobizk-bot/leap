module
public import CompPoly.Data.Bytes.Bias
@[expose] public section
namespace LeapReducibilityFixture

theorem importedValue : fieldSize + fieldSize = 6 := by norm_num [fieldSize]
theorem importedOpaque : opaqueSize = 5 := by norm_num [opaqueSize]
theorem importedImplicit : implicitSize = 7 := by norm_num [implicitSize]
theorem importedInstance : instanceSize = 11 := by norm_num [instanceSize]

end LeapReducibilityFixture
end
