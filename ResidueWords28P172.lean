import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p22_40 : pGoal base e22 e40 :=
  pIndexed_sound base (p:=[v16, v17, v21, v20, v22, v18, v14, v10, v27, v23, v19, v15, v12, v13, v9, v25, v24, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e21, e24, e27, e28, e25, e19, e13, e38, e32, e26, e20, e17, e15, e12, e36, e33, e34, e37, e41, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem p22_41 : pGoal base e22 e41 :=
  pIndexed_sound base (p:=[v16, v17, v21, v20, v22, v18, v14, v12, v13, v9, v25, v24, v26, v11, v15, v19, v23, v27, v10, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e21, e24, e27, e28, e25, e19, e16, e15, e12, e36, e33, e34, e37, e14, e20, e26, e32, e38, e40, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem p23_24 : pGoal base e23 e24 :=
  pIndexed_sound base (p:=[v16, v18, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9, v13, v17])
    (q:=[e22, e19, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36, e12, e18]) (by decide)

theorem p23_25 : pGoal base e23 e25 :=
  pIndexed_sound base (p:=[v16, v17, v13, v9, v25, v21, v20, v22, v26, v24, v27, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10, v14, v18])
    (q:=[e21, e18, e12, e36, e30, e27, e28, e31, e34, e35, e32, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2, e40, e13, e19]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
