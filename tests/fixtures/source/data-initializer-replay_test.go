package config

import (
	"encoding/json"
	"net"
	"os"
	"strconv"
	"testing"
)

func TestInitializerUses(t *testing.T) {
	raw, err := os.ReadFile("configuration.json")
	if err != nil {
		t.Fatal(err)
	}
	var supplied [][]string
	if err := json.Unmarshal(raw, &supplied); err != nil {
		t.Fatal(err)
	}
	if len(supplied) != 2 || len(supplied[0]) != 2 || len(supplied[1]) != 2 ||
		supplied[0][0] == supplied[1][0] || supplied[0][1] == supplied[1][1] {
		t.Fatal("expected two distinct input values")
	}
	type hostCase struct{ got, want string }
	hosts := []hostCase{
		{Direct(), "relay.example"}, {Named(), "relay.example"},
		{Configured("fixed.example"), "fixed.example"},
	}
	for _, env := range supplied {
		if Named() != "relay.example" {
			t.Fatalf("unexpected initializer in %s", env[0])
		}
		hosts = append(hosts, hostCase{Configured(env[1]), env[1]})
	}
	for _, host := range hosts {
		address := net.JoinHostPort(host.got, strconv.Itoa(Port()))
		name, service, err := net.SplitHostPort(address)
		if err != nil || name != host.want || service != "443" {
			t.Fatalf("address %q: got %q, %q, %v", address, name, service, err)
		}
	}
	if label := "Relay: " + Direct(); label != "Relay: relay.example" || !Enabled() {
		t.Fatal("unexpected display or switch initialization")
	}
}
