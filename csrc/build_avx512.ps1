# Reproducible Windows VS 2022 BuildTools C++20/AVX-512F DLL build script.
$ErrorActionPreference = 'Stop'
$RepoRoot = Split-Path -Parent $PSScriptRoot
$OutDir = Join-Path $RepoRoot 'artifacts\build'
New-Item -ItemType Directory -Force -Path $OutDir | Out-Null

$VcvarsCandidates = @(
    'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat',
    'C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat',
    'C:\Program Files\Microsoft Visual Studio\2022\Professional\VC\Auxiliary\Build\vcvars64.bat',
    'C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat'
)
$Vcvars = $VcvarsCandidates | Where-Object { Test-Path $_ } | Select-Object -First 1
if (-not $Vcvars) {
    throw "VS 2022 vcvars64.bat not found."
}

$Src = Join-Path $RepoRoot 'csrc\chopcert_avx512.cpp'
$OutDll = Join-Path $OutDir 'chopcert_avx512.dll'
$StagedDll = Join-Path $OutDir 'chopcert_avx512.new.dll'
$OutObj = Join-Path $OutDir 'chopcert_avx512.obj'

$Cmd = "`"$Vcvars`" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /LD /W3 `"$Src`" /Fe:`"$StagedDll`" /Fo:`"$OutObj`""
cmd /c $Cmd
if ($LASTEXITCODE -ne 0) {
    throw "cl.exe failed with exit code $LASTEXITCODE"
}
[System.IO.File]::Move($StagedDll, $OutDll, $true)
Remove-Item -Force -ErrorAction SilentlyContinue (Join-Path $OutDir 'chopcert_avx512.new.lib'), (Join-Path $OutDir 'chopcert_avx512.new.exp')
Write-Host "Built $OutDll successfully."
