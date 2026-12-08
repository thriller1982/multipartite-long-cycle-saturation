import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p2_10 : pGoal base e2 e10 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v8, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v7])
    (q:=[e1, e0, e8, e7, e11, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e6]) (by decide)

theorem p2_11 : pGoal base e2 e11 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3])
    (q:=[e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40]) (by decide)

theorem p2_12 : pGoal base e2 e12 :=
  pIndexed_sound base (p:=[v2, v7, v5, v8, v3, v10, v14, v18, v16, v17, v13, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6, v1, v0, v9])
    (q:=[e10, e4, e7, e11, e40, e13, e19, e22, e21, e18, e15, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3, e9, e0, e39]) (by decide)

theorem p2_13 : pGoal base e2 e13 :=
  pIndexed_sound base (p:=[v2, v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v7, v5, v8, v3, v10])
    (q:=[e1, e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e6, e4, e7, e11, e40]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
