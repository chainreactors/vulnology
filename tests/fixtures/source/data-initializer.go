package config

// 同一名称可绑定到常量或入参。
const relay = "relay.example"

func Direct() string {
	endpoint := "relay.example"
	return endpoint
}

func Named() string {
	var endpoint = relay
	return endpoint
}

func Configured(relay string) string {
	endpoint := relay
	return endpoint
}

func Port() int {
	port := 443
	return port
}

func Enabled() bool {
	enabled := true
	return enabled
}
