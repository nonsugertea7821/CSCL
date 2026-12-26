@echo off
rem Runs the backend: it is built when a source of it has changed. What there is to do is told by the backend. Usage: cscl\run.cmd command ...
setlocal
for /f "tokens=1,2" %%a in (%~dp0lean.pin) do if "%%a"=="windows" set "lean=%~dp0..\.cache\%%b"
if not exist "%lean%" (
  powershell -NoProfile -ExecutionPolicy Bypass -File "%~dp0fetch.ps1"
  if errorlevel 1 exit /b 1
)
set "PATH=%lean%\bin;%PATH%"
set "LEAN_SYSROOT=%lean%"
pushd "%~dp0backend"
lake build -q --log-level=error cscl
if errorlevel 1 (popd& echo [FAIL] tool:lean / code:not_built 1>&2& exit /b 1)
popd
"%~dp0..\.cache\backend\bin\cscl.exe" %*
