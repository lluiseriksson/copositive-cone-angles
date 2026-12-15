import Lake
open Lake DSL

package «CopositiveAngles» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «CopositiveAngles» where
  roots := #[
    `CopositiveAngles.OrdFieldCore,
    `CopositiveAngles.Theorem1AcuteConeSum,
    `CopositiveAngles.Theorem2Gamma5,
    `CopositiveAngles.Theorem3CP5Criticality,
    `CopositiveAngles.Theorem4And5AsymptoticSmallDim
  ]
