import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p11_40 : pGoal base e11 e40 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13]) (by decide)

theorem p11_41 : pGoal base e11 e41 :=
  pIndexed_sound base (p:=[v3, v10, v14, v18, v16, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v15, v12, v13, v9, v0, v1, v2, v7, v5, v8, v6, v4])
    (q:=[e40, e13, e19, e22, e21, e24, e30, e33, e35, e32, e29, e28, e31, e37, e14, e17, e15, e12, e39, e0, e1, e10, e4, e7, e5, e3]) (by decide)

theorem p12_13 : pGoal base e12 e13 :=
  pIndexed_sound base (p:=[v9, v25, v21, v20, v23, v27, v24, v26, v22, v18, v14, v12, v13, v17, v16, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10])
    (q:=[e36, e30, e27, e29, e32, e35, e34, e31, e25, e19, e16, e15, e18, e21, e23, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2, e40]) (by decide)

theorem p12_14 : pGoal base e12 e14 :=
  pIndexed_sound base (p:=[v9, v25, v21, v20, v22, v26, v24, v27, v23, v19, v15, v12, v13, v17, v16, v18, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11])
    (q:=[e36, e30, e27, e28, e31, e34, e35, e32, e26, e20, e17, e15, e18, e21, e22, e19, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
